/*
 * This file is part of the OpenJML project. 
 * Author: David R. Cok
 */
package org.jmlspecs.openjml.esc;

import org.openjml.IAPI;

import java.io.PrintWriter;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;

import javax.tools.JavaFileObject;

import org.jmlspecs.openjml.JmlOption;
import org.jmlspecs.openjml.JmlOptions;
import org.jmlspecs.openjml.JmlPretty;
import org.jmlspecs.openjml.JmlSpecs;
import org.jmlspecs.openjml.JmlTree.JmlClassDecl;
import org.jmlspecs.openjml.JmlTree.JmlMethodDecl;
import org.jmlspecs.openjml.Main;
import org.jmlspecs.openjml.RecordSpecs;
import org.jmlspecs.openjml.Strings;
import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjml.ext.Modifiers;
import org.openjml.IProverResult;
import org.jmlspecs.openjml.proverinterface.ProverResult;
import org.jmlspecs.openjml.visitors.JmlTreeScanner;

import com.sun.tools.javac.code.Flags;
import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.code.Symbol.ClassSymbol;
import com.sun.tools.javac.code.Symbol.MethodSymbol;
import com.sun.tools.javac.code.Symtab;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCClassDecl;
import com.sun.tools.javac.tree.JCTree.JCCompilationUnit;
import com.sun.tools.javac.tree.JCTree.JCMethodDecl;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.JCDiagnostic;
import com.sun.tools.javac.util.Log;
import com.sun.tools.javac.util.Log.WriterKind;
import com.sun.tools.javac.util.Name;
import com.sun.tools.javac.util.Options;
import com.sun.tools.javac.util.PropagatedException;

/**
 * This class is the main driver for executing ESC on a Java/JML AST. It
 * formulates the material to be proved, initiates the proofs, and obtains and
 * reports the results. The class is also a TreeScanner so that it can easily
 * walk the tree to find all class and method declarations.
 * <P>
 * To use, instantiate an instance of JmlEsc, and then call either visitClassDef
 * or visitMethodDef; various options from JmlOptions will be used. In particular,
 * the -boogie option affects which implementation of ESC is used,
 * and the -prover and -exec options (and the openjml.prover... properties)
 * determine which prover is used.
 * 
 * @author David R. Cok
 */
public class JmlEsc extends JmlTreeScanner {
    
    final static boolean debugEsc = org.jmlspecs.openjml.Utils.debug("esc");

    /** The key used to register an instance of JmlEsc in the compilation context */
    protected static final Context.Key<JmlEsc> escKey =
        new Context.Key<JmlEsc>();

    /** The method used to obtain the singleton instance of JmlEsc for this compilation context */
    public static JmlEsc instance(Context context) {
        JmlEsc instance = context.get(escKey);
        if (instance == null) {
            instance = new JmlEsc(context);
            context.put(escKey,instance);
        }
        return instance;
    }

    /**
     * Returns the JmlEsc instance for this context if it has already been created,
     * or {@code null} if it has not.  Unlike {@link #instance}, this method never
     * triggers construction and is therefore safe to call from a cancellation thread.
     */
    public static JmlEsc getIfCreated(Context context) {
        return context.get(escKey);
    }

    /** Used to obtain cached symbols, such as basic types */
    /*@non_null*/ Symtab syms;
    
    /** The tool to log problem reports */ 
    /*@non_null*/ Log log;
    
    /** The OpenJML utilities object */
    /*@non_null*/ Utils utils;
    
    /** true if compiler options are set to a verbose mode */
    boolean verbose;
    
    /** Just for debugging esc */
    public static boolean escdebug = false; // May be set externally to enable debugging while testing
    
    /** The assertion adder instance used to translate */
    public JmlAssertionAdder assertionAdder;
    
    /** The JmlEsc constructor, which initializes all the tools and other fields. */
    public JmlEsc(Context context) {
        super(context);
        if (org.jmlspecs.openjml.Utils.debugInst) Utils.debugOut().println("JMLESC");
        this.syms = Symtab.instance(context);
        this.log = Log.instance(context);
        this.utils = Utils.instance(context);
        
    }
    
    /** Whether checkEncodings has run (once per compilation) */
    private boolean encodingsChecked = false;

    /** Warns about each encoding the options explicitly request that the prover does not support, or is not known to */
    protected void checkEncodings() {
        String prover = pickProver(context);
        if ("false".equals(JmlOption.FPREAL.value(context))) {
            warnUnsupported(prover, org.smtlib.SolverCapabilities.Capability.FLOATING_POINT,
                    "the SMT-LIB FloatingPoint theory", "--no-fpreal");
        }
        if (!JmlOption.useFPTheory(context) && "datatype".equals(JmlOption.FPREAL_ENCODING.value(context))) {
            warnUnsupported(prover, org.smtlib.SolverCapabilities.Capability.DATATYPES,
                    "SMT datatypes", "--fpreal-encoding=datatype");
        }
        if ("true".equals(JmlOption.SMT_STRINGS.value(context))) {
            warnUnsupported(prover, org.smtlib.SolverCapabilities.Capability.STRINGS,
                    "the SMT-LIB Strings theory", "--smt-strings");
        }
    }

    private void warnUnsupported(String prover, org.smtlib.SolverCapabilities.Capability capability, String what, String option) {
        switch (JmlOption.proverSupports(prover, capability)) {
            case NO -> utils.warning("esc.unsupported.encoding", prover, what, option);
            case UNKNOWN -> utils.warning("esc.unknown.encoding", prover, what, option);
            case YES -> {}
        }
    }

    /** Initializes assertionAdder and proverToUse and translates the argument */
    public void check(JCTree tree) {
        this.verbose = escdebug || Options.instance(context).isSet("-verbose") // The Java verbose option
                || utils.jmlverbose >= Utils.JMLVERBOSE;
        if (!encodingsChecked) {
            encodingsChecked = true;
            checkEncodings();
        }
        RecordSpecs.instance(context).finishAccessors(); // Those of records loaded during attribution
        // For a single method (cf. IAPI.doESC), the options of the enclosing classes
        int pushed = tree instanceof JmlMethodDecl m ? pushEnclosingOptions(m.sym.owner) : 0;
        this.assertionAdder = new JmlAssertionAdder(context, true, false);
        try {
            if (tree instanceof JCTree.JCModuleDecl) return;  // module-info.java has no methods to prove
        	//org.jmlspecs.openjml.esc.JmlAssertionAdder.CheckTree.check(context,tree);
            // FIXME - would prefer for esc to just translate the methods that are to be proved
            // We convert the whole tree first
//        	System.out.println("ESC " + tree.getClass());
//        	if (tree instanceof JmlCompilationUnit) System.out.println("  CU  " + ((JmlCompilationUnit)tree).sourcefile);
//        	if (tree instanceof JmlClassDecl) System.out.println("  CL  " + ((JmlClassDecl)tree).sym + " " + ((JmlClassDecl)tree).sourcefile );
        	int nerrors = log.nerrors;
            assertionAdder.convert(tree); // get at the converted tree through the map
			if (nerrors != log.nerrors) {
				throw new PropagatedException(new RuntimeException());
			}
            // And then we walk the tree to see which items are to be proved
            tree.accept(this);
        } catch (PropagatedException e) {
            Throwable cause = e.getCause();
            if (cause instanceof Main.JmlCanceledException ce) {
                // Cancellation propagated out of a method proof - set canceled and re-throw.
                Main.instance(context).canceled = true;
                count(IProverResult.ERROR);
                throw ce;
            }
            // Class-level conversion error (e.g. assertionAdder.convert produced new errors).
            // Do NOT set canceled so that subsequent classes can still be checked.
        	utils.progress(1,Utils.PROGRESS,"Operation not performed because of parse or type errors");
            count(IProverResult.ERROR);
        } catch (Main.JmlCanceledException e) {
            // Direct cancellation (e.g. canceled flag set before tree.accept(this)).
            Main.instance(context).canceled = true;
            count(IProverResult.ERROR);
            throw e;
        } catch (Exception e) {
            count(IProverResult.ERROR);
            String info = "";
            if (tree instanceof JCClassDecl) info = "class " + ((JCClassDecl)tree).name.toString();
            if (tree instanceof JCCompilationUnit) info = "compilation unit " + (((JCCompilationUnit)tree).sourcefile.toString());
            log.error("jml.internal","Should not be catching a " + e.getClass().getName() + " in JmlEsc.check: "+ e.toString() + " while translating " + info);
            Utils.conditionalPrintStack(e);
        } finally {
            while (pushed-- > 0) JmlOptions.instance(context).popOptions();
        }
    }

    /** Pushes the options of sym, if it is a class, and of the classes enclosing it, outermost first; returns the
     *  number of pushes */
    private int pushEnclosingOptions(Symbol sym) {
        if (sym == null || sym instanceof Symbol.PackageSymbol) return 0;
        int n = pushEnclosingOptions(sym.owner);
        var ts = sym instanceof ClassSymbol c ? JmlSpecs.instance(context).get(c) : null;
        if (ts == null || ts.javaDecl == null) return n;
        JmlOptions.instance(context).pushOptions(ts.javaDecl);
        return n + 1;
    }
    
    @Override
    public void visitTopLevel(JCCompilationUnit node) {
        if (debugEsc) Utils.debugOut().println("[esc] toplevel: " + node.sourcefile);
        JavaFileObject p = log.useSource(node.sourcefile);
        super.visitTopLevel(node);
        log.useSource(p);
    }
    
    /** Visit a class definition */
    @Override
    public void visitClassDef(JCClassDecl node) {
        if (debugEsc) Utils.debugOut().println("[esc] Class: " + node.sym.owner + " " + node.name);
        boolean savedMethodsOK = allMethodsOK;
        allMethodsOK = true;
        JmlOptions.instance(context).pushOptions((JmlClassDecl)node);

        // The super class takes care of visiting all the methods
        //System.out.println("ABOUT TO P{RINT " + JmlOption.VERBOSENESS.getInt(context) + " " + utils.jmlverbose);
        utils.progress(0,Utils.PROGRESS,"Proving methods in " + utils.classQualifiedName(node.sym) ); //$NON-NLS-1$
        long classStart = System.currentTimeMillis();
        boolean doDefsInSortedOrder = true;
        if (doDefsInSortedOrder && !utils.testingMode) { // Don't sort in tests because too many golden outputs were created before sorting
            scan(node.mods);
            scan(node.typarams);
            scan(node.extending);
            scan(node.implementing);
            JCTree[] arr = node.defs.toArray(new JCTree[node.defs.size()]);
            Arrays.sort(arr, new java.util.Comparator<JCTree>() { 
                public int compare(JCTree o, JCTree oo) { 
                    Name n = o instanceof JCClassDecl ? ((JCClassDecl)o).name : o instanceof JCMethodDecl ? ((JCMethodDecl)o).getName() : null;
                    Name nn = oo instanceof JCClassDecl ? ((JCClassDecl)oo).name : oo instanceof JCMethodDecl ? ((JCMethodDecl)oo).getName() : null;
                    return n == nn ? 0 : n == null ? -1 : nn == null ? 1 : n.toString().compareToIgnoreCase(nn.toString());
                } 
                });
            for (JCTree d: arr) {
                scan(d);
            }
        } else {
            super.visitClassDef(node);
        }
        // The synthetic static initialization method (#1152); its body repeats the static blocks, so it is
        // not scanned for nested classes again
        JmlMethodDecl clinit = assertionAdder.clinitDecls.get(node.sym);
        if (clinit != null) proveMethodDecl(clinit);
        long classDuration = System.currentTimeMillis() - classStart;
        utils.progress(0,Utils.PROGRESS,"Completed proving methods in " + utils.classQualifiedName(node.sym) +  //$NON-NLS-1$
                (utils.testingMode || !JmlOption.SHOW_SUMMARY.isSet(context) ? "" : String.format(" [%4.2f secs]", (classDuration/1000.0)))); //$NON-NLS-1$
        {
            classes++;
            if (allMethodsOK) classesOK++;
        }
        allMethodsOK = savedMethodsOK;
        JmlOptions.instance(context).popOptions();
    }
    
    /** When we visit a method declaration, we translate and prove the method;
     * we do not walk into the method any further from this call, only through
     * the translation mechanism.  
     */
    @Override
    public void visitMethodDef(/*@non_null*/ JCMethodDecl decl) {
        if (debugEsc) Utils.debugOut().println("[esc] Method: " + decl.sym.owner + " " + decl.sym);
        if (decl.sym.isConstructor() && decl.sym.owner.isAnonymous()) {
            // Constructors for anonymous classes are not explicit. They are checked
            // in the course of instantiating the anonymous object, if that code is translated.
            if (!assertionAdder.separateAnonymousClasses.contains(decl.sym.owner)) return;
        }

        // Generated constructors are proved too, because they include all the initialization, and so are a record's implicit
        // constructor and accessors: callers assume the record's invariants and any inherited or .jml specifications
        if (!(decl instanceof JmlMethodDecl)) {
            utils.warning("jml.internal","Unexpected non-JmlMethodDecl in JmlEsc - not checking " + utils.abbrevMethodSig(decl.sym));
            return;
        }
        JmlMethodDecl methodDecl = (JmlMethodDecl)decl;

        // Do any nested classes and methods first (which will recursively call visitMethodDef)
        // The method's options, including skipesc, apply to them too
        JmlOptions.instance(context).pushOptions(methodDecl);
        try {
            super.visitMethodDef(methodDecl);
        } finally {
            JmlOptions.instance(context).popOptions();
        }
        proveMethodDecl(methodDecl);
    }

    /** Proves one method, unless it is skipped or filtered out */
    protected void proveMethodDecl(JmlMethodDecl methodDecl) {
        // filter is applied even to a skipesc method, so that a --method item that selects it is recorded as
        // matching a method (cf. Utils.warnUnmatchedMethodItems)
        var reason = utils.filter(methodDecl);
        if (reason != null && !skip(methodDecl)) {
            markMethodSkipped(methodDecl," (" + reason + ")"); //$NON-NLS-1$ // FIXME excluded by -method or -exclude
            return;
        }

        JmlOptions.instance(context).pushOptions(methodDecl);
        try {
            if (JmlOption.SKIPESC.isSet(context)) {
                markMethodSkipped(methodDecl," (excluded by skipesc)"); //$NON-NLS-1$
                return;
            }
            // Stop immediately if ESC was cancelled between methods.
            if (Main.instance(context).canceled) throw new Main.JmlCanceledException("");
            doMethod(methodDecl);
        } catch (PropagatedException e) {
            // Full cancel: propagate so the entire ESC run stops.
            if (Main.instance(context).canceled) throw e;
            // Abort-current-only (abortCurrentProof): result already reported by
            // doMethod's finally block.  Let the loop continue with the next method.
        } finally {
            JmlOptions.instance(context).popOptions();
        }
        return;        
    }
    
    /** True if skipesc applies to the method, by its own declaration or the current options (those of its enclosing scopes) */
    public boolean skip(JmlMethodDecl methodDecl) {
        return isSetFor(methodDecl, JmlOption.SKIPESC);
    }
    
    // FIXME - perhaps should not be in JmlEsc
    /** As skip, for skiprac. A model method of a skipped class is not skipped: specifications elsewhere may use it. */
    public boolean skipRac(JmlMethodDecl methodDecl) {
        return !Utils.isJML(methodDecl.mods) && isSetFor(methodDecl, JmlOption.SKIPRAC);
    }

    private boolean isSetFor(JmlMethodDecl methodDecl, JmlOption option) {
        JmlOptions.instance(context).pushOptions(methodDecl);
        try {
            return option.isSet(context);
        } finally {
            JmlOptions.instance(context).popOptions();
        }
    }
    
    public IProverResult markMethodSkipped(JmlMethodDecl methodDecl, String reason) {
        if (JmlOption.SHOW_SKIPPED.isSet(context)) utils.progress(1,Utils.PROGRESS,"Skipping proof of " + utils.abbrevMethodSig(methodDecl.sym) + reason); //$NON-NLS-1$
        
        // FIXME - this is all a duplicate from MethodProverSMT
        IProverResult.IFactory factory = new IProverResult.IFactory() {
            @Override
            public IProverResult makeProverResult(JmlMethodDecl decl, String prover, IProverResult.Kind kind, java.util.Date start) {
                ProverResult pr = new ProverResult(prover,kind,decl);
                pr.methodDecl = decl;
                if (start != null) {
                    pr.accumulateDuration((pr.timestamp().getTime()-start.getTime())/1000.);
                    pr.setTimestamp(start);
                }
                return pr;
            }
        };
        IProverResult res = factory.makeProverResult(methodDecl,"",IProverResult.SKIPPED,new java.util.Date());
        IAPI.IProofResultListener proofResultListener = context.get(IAPI.IProofResultListener.class);
        if (proofResultListener != null) proofResultListener.reportProofResult(methodDecl, res);
        count(IProverResult.SKIPPED, methodDecl.sym);
        return res;
    }
    
    /** Returns the prover specified by the options. */
    public static String pickProver(Context context) {
        // Pick a prover to use
        String proverToUse = JmlOption.PROVER.value(context);
        return proverToUse;
    }
    
    // volatile ensures the cancel-handler thread sees the value written by the ESC thread
    volatile MethodProverSMT currentMethodProver = null;

    public void abort() {
        if (currentMethodProver != null) currentMethodProver.abort();
    }
    
    /** Do the actual work of proving the method */
    protected IProverResult doMethod(/*@non_null*/ JmlMethodDecl methodDecl) {
        boolean printPrograms = this.verbose || JmlOption.SHOW.includes(context, "translated", "all", "program");
                
        String proverToUse = pickProver(context);

        // A method without a body is checked too: its specs' well-definedness and reads (#896)
        boolean testingMode = Options.instance(context).getBoolean(JmlOption.JMLTESTING.optionName());

        //System.out.println("DOING " + utils.abbrevMethodSig(methodDecl.sym));
        String sig = utils.abbrevMethodSig(methodDecl.sym);
        utils.progress(0,Utils.PROGRESS,"Starting proof of " + sig + " with prover " + (testingMode ? "!!!!" : proverToUse)); //$NON-NLS-1$ //$NON-NLS-2$
        long methodStart = System.currentTimeMillis();
        log.resetRecord();

        IAPI.IProofResultListener proofResultListener = context.get(IAPI.IProofResultListener.class);
        if (proofResultListener != null) proofResultListener.reportProofResult(methodDecl, new ProverResult(proverToUse,IProverResult.RUNNING,methodDecl));

        // The code in this method decides whether to attempt a proof of this method.
        // If so, it sets some parameters and then calls proveMethod
        

        // print the body of the method to be proved
        if (printPrograms) {
            PrintWriter noticeWriter = log.getWriter(WriterKind.NOTICE);
            noticeWriter.println(Strings.empty);
            noticeWriter.println("--------------------------------------"); //$NON-NLS-1$
            noticeWriter.println(Strings.empty);
            noticeWriter.println("STARTING PROOF OF " + utils.abbrevMethodSig(methodDecl.sym)); //$NON-NLS-1$
            noticeWriter.println(JmlSpecs.instance(context).getDenestedSpecs(methodDecl.sym));
            noticeWriter.println(JmlPretty.write(methodDecl.body));
        }
        
        IProverResult res = null;
        try {
            try {
                {
                    // Set the prover before checking canceled: either this check sees a cancel,
                    // or cancelEsc() sees the prover and aborts it.
                    currentMethodProver = new MethodProverSMT(this);
                    if (Main.instance(context).canceled) throw new Main.JmlCanceledException("");
                    Utils.testFault("prove");
                    res = currentMethodProver.prove(methodDecl,proverToUse);
                    currentMethodProver = null;
                }
                long duration = System.currentTimeMillis() - methodStart;
                utils.progress(1,Utils.PROGRESS,"Completed proof of " + sig  //$NON-NLS-1$
                        + " with prover " + (testingMode ? "!!!!" : proverToUse)  //$NON-NLS-1$
                        + " - "
                        + (  res.isSat() ? "with warnings"
                           : res.result() == IProverResult.UNSAT ? "no warnings"
                                   : res.result().toString())
                        + ((testingMode || !JmlOption.SHOW_SUMMARY.isSet(context)) ? "" : String.format(" [%4.2f secs]", (duration/1000.0)))
                        );
                count(res.result(), methodDecl.sym);
            } catch (PropagatedException e) {
                // Unwrap so the outer catches can dispatch on the real exception type.
                // If the cause is a cancellation it goes to catch(JmlCanceledException);
                // otherwise it goes to catch(Throwable) for error reporting.
                Throwable cause = e.getCause();
                if (cause instanceof RuntimeException re) throw re;
                if (cause instanceof Error err) throw err;
                throw e;  // cause is checked or null - outer Throwable handler picks this up
            }
        } catch (Main.JmlCanceledException e) {
            res = new ProverResult(proverToUse,ProverResult.CANCELLED,methodDecl);
            utils.progress(1,Utils.PROGRESS,"Proof CANCELLED of " + utils.abbrevMethodSig(methodDecl.sym)  //$NON-NLS-1$
            + " with prover " + (testingMode ? "!!!!" : proverToUse)  //$NON-NLS-1$
            + " - exception"
            );
            throw new PropagatedException(e);
        } catch (Throwable e) {
            JCDiagnostic d;
            if (e instanceof SMTTranslator.JmlBVException) {
            	d = utils.errorDiag(log.currentSource(), methodDecl, "jml.message", "Proof aborted because bit-vector operations are not supported. Use option -escBV=true");
            } else {
            	d = utils.caughtFailureDiag(log.currentSource(), methodDecl, "Prover", e);
            }
            log.report(d);
            count(IProverResult.ERROR);
            res = new ProverResult(proverToUse,ProverResult.ERROR,methodDecl).setOtherInfo(d);
            utils.progress(1,Utils.PROGRESS,"Proof ABORTED of " + utils.abbrevMethodSig(methodDecl.sym)  //$NON-NLS-1$
                    + " with prover " + (testingMode ? "!!!!" : proverToUse)  //$NON-NLS-1$
                    + " - exception"
                    );
            // FIXME - add a message? use a factory?
        } finally {
        	if (proofResultListener != null) proofResultListener.reportProofResult(methodDecl, res);
        	if (proofResultListener != null) proofResultListener.reportProofResult(methodDecl, new ProverResult(proverToUse,IProverResult.COMPLETED,methodDecl));
            //System.out.println("END " + utils.abbrevMethodSig(methodDecl.sym));
        }
        return res;
    }
        
    public Map<IProverResult.Kind,Integer> counts = new HashMap<>();
    //public Map<IProverResult.Kind,Integer> modelcounts = new HashMap<>();
    public int classes;
    public int classesOK;
//    public int classesModel;
//    public int methodsModel;
    public boolean allMethodsOK;
    
    private long startTime;
    
    public void initCounts() {
        classes = classesOK = 0;
        counts.clear();
        startTime = System.currentTimeMillis();
    }
    
    public void count(IProverResult.Kind r, MethodSymbol sym) {
//        if (utils.isModel(sym) || utils.isModel(sym.owner)) {
//            modelcounts.put(r, modelvalue(r) + 1);
//        } else {
            count(r);
//        }
    }
    public void count(IProverResult.Kind r) {
        counts.put(r,  value(r) + 1);
        if (r != IProverResult.UNSAT) allMethodsOK = false;
    }
    
    public int value(IProverResult.Kind r) {
        Integer i = counts.get(r);
        return i == null ? 0 : i;
    }
    
//    public int modelvalue(IProverResult.Kind r) {
//        Integer i = modelcounts.get(r);
//        return i == null ? 0 : i;
//    }
    
//    public int allmodelvalue() {
//        int sum = 0;
//        for (Integer i: modelcounts.values()) {
//            if (i == null) i = 0;
//            sum += i;
//        }
//        return sum;
//    }
    
    public int allvalue() {
        int sum = 0;
        for (Integer i: counts.values()) {
            sum += i;
        }
        return sum;
    }
    
    public String reportCounts() {
        StringBuilder s = new StringBuilder();
        int t = 0; int tt;
        s.append("Summary:" + Strings.eol);
        s.append("  Valid:        " + (tt=value(IProverResult.UNSAT)) + Strings.eol);
        t += tt;
        s.append("  Invalid:      " + (tt=value(IProverResult.SAT)+value(IProverResult.POSSIBLY_SAT)+value(IProverResult.UNKNOWN)) + Strings.eol);
        t += tt;
        s.append("  Infeasible:   " + (tt=value(IProverResult.INFEASIBLE)) + Strings.eol);
        t += tt;
        s.append("  Timeout:      " + (tt=value(IProverResult.TIMEOUT)) + Strings.eol);
        t += tt;
        s.append("  Error:        " + (tt=value(IProverResult.ERROR)) + Strings.eol);
        t += tt;
        s.append("  Skipped:      " + (tt=value(IProverResult.SKIPPED)) + Strings.eol);
        t += tt;
        s.append(" TOTAL METHODS: " + t + Strings.eol);
        if (t != allvalue()) s.append("  DISCREPANCY " + t + " vs. " + allvalue() + Strings.eol);
        s.append(" Classes:       " + classesOK + " proved of " + classes + Strings.eol);
//        s.append(" Model Classes: " + classesModel + Strings.eol);
//        s.append(" Model methods: " + modelvalue(IProverResult.UNSAT) + " proved of " + allmodelvalue() + Strings.eol);
        long duration = System.currentTimeMillis() - startTime;
        s.append(" DURATION: " + String.format("%12.1f",(duration/1000.0)) + " secs" + Strings.eol);
        return s.toString();
    }
    
//    // FIXME - move these away from being globals
}

