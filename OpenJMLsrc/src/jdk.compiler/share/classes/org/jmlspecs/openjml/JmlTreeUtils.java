package org.jmlspecs.openjml;

import static com.sun.tools.javac.code.Flags.BLOCK;
import static com.sun.tools.javac.code.Flags.FINAL;
import static com.sun.tools.javac.code.Flags.PUBLIC;
import static com.sun.tools.javac.code.Flags.STATIC;
import static com.sun.tools.javac.code.Flags.STRICTFP;

import java.util.Arrays;
import java.util.Iterator;
import java.util.Map;

import javax.lang.model.type.TypeKind;

import org.jmlspecs.openjml.IJmlClauseKind.ModifierKind;
import org.jmlspecs.openjml.JmlTree.*;
import org.jmlspecs.openjml.Main.JmlCanceledException;
import org.jmlspecs.openjml.Utils.JmlNotImplementedException;
import org.jmlspecs.openjml.esc.JmlAssertionAdder;
import org.jmlspecs.openjml.esc.Label;
import org.jmlspecs.openjml.ext.JmlPrimitiveTypes;
import org.jmlspecs.openjml.ext.LocsetExtensions;
import org.jmlspecs.openjml.ext.MiscExpressions;
import org.jmlspecs.openjml.ext.Operators;

import static org.jmlspecs.openjml.ext.FunctionLikeExpressions.*;
import static org.jmlspecs.openjml.ext.MiscExpressions.*;
import static org.jmlspecs.openjml.ext.StateExpressions.*;
import static org.jmlspecs.openjml.ext.StatementExprExtensions.*;

import com.sun.tools.javac.code.*;
import com.sun.tools.javac.code.Symbol.OperatorSymbol;
import com.sun.tools.javac.code.Symbol.ClassSymbol;
import com.sun.tools.javac.code.Symbol.MethodSymbol;
import com.sun.tools.javac.code.Symbol.TypeSymbol;
import com.sun.tools.javac.code.Symbol.VarSymbol;
import com.sun.tools.javac.code.Type.ClassType;
import com.sun.tools.javac.code.Type.IntersectionClassType;
import com.sun.tools.javac.code.Type.MethodType;
import com.sun.tools.javac.code.Type.TypeVar;
import com.sun.tools.javac.comp.AttrContext;
import com.sun.tools.javac.comp.Env;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.comp.JmlResolve;
import com.sun.tools.javac.comp.JmlOperators;
import com.sun.tools.javac.jvm.ClassReader;
import com.sun.tools.javac.parser.JmlParser;
import com.sun.tools.javac.parser.JmlToken;
import com.sun.tools.javac.resources.javac;
import com.sun.tools.javac.tree.*;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.JCDiagnostic.DiagnosticPosition;
import com.sun.tools.javac.util.List;
import com.sun.tools.javac.util.ListBuffer;
import com.sun.tools.javac.util.Log;
import com.sun.tools.javac.util.Log.WriterKind;
// TODO import com.sun.tools.sjavac.Source;
import com.sun.tools.javac.util.Name;
import com.sun.tools.javac.util.Names;
import com.sun.tools.javac.util.Position;
import com.sun.tools.javac.util.PropagatedException;

/** This class holds a number of utility functions that create fragments of AST trees
 * (using a factory); the created trees are fully type and symbol attributed and so
 * are to be used in tree transformations after type attribution is complete
 * and successful.  It is the user's responsibility to ensure that the resulting
 * tree is legal (including flow checks) since there will be no further checking;
 * errors may easily result in crashes in code generation.
 * It is expected that these utilities will also be used by extension classes.
 * 
 * @author David Cok
 *
 */
public class JmlTreeUtils {

    /** The key to use to retrieve the instance of this class from the Context object. */
    //@ non_null
    public static final Context.Key<JmlTreeUtils> jmltreeutilsKey =
        new Context.Key<JmlTreeUtils>();

    /** A method that returns the unique instance of this class for the given Context
     * (creating it if it does not already exist).
     * 
     * @param context the Context whose JmlTreeUtils instance is wanted
     * @return the singleton instance (per Context) of this class
     */
    //@ non_null
    public static JmlTreeUtils instance(Context context) {
        JmlTreeUtils instance = context.get(jmltreeutilsKey);
        if (instance == null) {
            instance = new JmlTreeUtils(context);  // registers itself
        }
        return instance;
    }
    
    /** The qualified name of the Utils class that contains runtime utility methods */
    /*@non_null*/ final public static String utilsClassQualifiedName = "org.jmlspecs.runtime.Utils";
   // /*@non_null*/ final public static String TYPEClassQualifiedName = "org.jmlspecs.runtime.internal.TYPE";

    /** The Context in which this object was constructed */ 
    //@ non_null
    /*@non_null*/ final protected Context context;
    
    /** The Attr tool for this context */
    /*@non_null*/ final protected JmlAttr attr;
    
    /** The Log tool for this context */
    /*@non_null*/ final protected Log log;
    
    /** The symbol table from the compilation context, initialized in the constructor */
    /*@non_null*/ final public Symtab syms;
    
    /** The Names table from the compilation context, initialized in the constructor */
    /*@non_null*/ final public Names names;
    
    /** The Utils tool for this context */
    /*@non_null*/ final protected Utils utils;
    
    /** The Resolve tool for this compilation context */
    /*@non_null*/ final protected JmlResolve rs;

    /** The Types utilities object for this compilation context */
    /*@non_null*/ final protected JmlTypes types;
    
//    /** The Env in which to do resolving */
//    /*@non_null*/ protected Env<AttrContext> attrEnv;
        
    /** The factory used to create AST nodes, initialized in the constructor */
    final public /*@ non_null */ JmlTree.Maker factory;

    // Cached values of all of these symbols
    private ClassSymbol utilsClass;  // Generated on demand using utilsClass()
    private JCIdent utilsClassIdent; // Generated on demand using utilsClassIdent()
    public OperatorSymbol andSymbol;
    public OperatorSymbol orSymbol;
    public OperatorSymbol intbitandSymbol;
    public OperatorSymbol longbitandSymbol;
    public OperatorSymbol bitandSymbol;
    public OperatorSymbol bitorSymbol;
    public OperatorSymbol notSymbol;
    public OperatorSymbol objecteqSymbol;
    public OperatorSymbol objectneSymbol;
    public OperatorSymbol booleqSymbol;
    public OperatorSymbol boolneSymbol;
    public OperatorSymbol intminusSymbol;
    public OperatorSymbol intplusSymbol;
    public OperatorSymbol intmultiplySymbol;
    public OperatorSymbol intdivideSymbol;
    public OperatorSymbol inteqSymbol;
    public OperatorSymbol intneqSymbol;
    public OperatorSymbol intgtSymbol;
    public OperatorSymbol intltSymbol;
    public OperatorSymbol intleSymbol;
    public OperatorSymbol longeqSymbol;
    public OperatorSymbol longleSymbol;
    public OperatorSymbol longltSymbol;
    public OperatorSymbol longminusSymbol;
    public OperatorSymbol longplusSymbol;
    public OperatorSymbol longmultiplySymbol;
    public OperatorSymbol longdivideSymbol;
    public JCLiteral trueLit;
    public JCLiteral falseLit;
    public JCLiteral zero;
    public JCLiteral longzero;
    public JCLiteral one;
    public JCLiteral longone;
    public JCLiteral nullLit;
    public JCLiteral maxIntLit;

    //final public ClassSymbol assertionFailureClass;
    public Name resultName;
    public Name caughtException;
    public Name TYPEName;
    
    /** Creates an instance in association with the given Context; 
     * do not call the constructor 
     * directly, except from derived classes.
     * 
     * @param context The compilation context
     */
    protected JmlTreeUtils(Context context) {
        this.context = context;
        context.put(jmltreeutilsKey, this); // self register
        this.attr = JmlAttr.instance(context);
        this.log = Log.instance(context);
        this.utils = Utils.instance(context);
        this.factory = JmlTree.Maker.fixedPosInstance(context); // Issue #905
        this.names = Names.instance(context);
        this.rs = JmlResolve.instance(context);
        this.syms = Symtab.instance(context);
        this.types = JmlTypes.instance(context);
    }
    
    private JmlOperators operators;
    
    public void init() {
    	operators = (JmlOperators)JmlOperators.instance(context);
        andSymbol = findBinOpSymbol(JCTree.Tag.AND,syms.booleanType);
        orSymbol = findBinOpSymbol(JCTree.Tag.OR,syms.booleanType);
        intbitandSymbol = findBinOpSymbol(JCTree.Tag.BITAND,syms.intType);
        longbitandSymbol = findBinOpSymbol(JCTree.Tag.BITAND,syms.longType);
        bitandSymbol = findBinOpSymbol(JCTree.Tag.BITAND,syms.booleanType);
        bitorSymbol = findBinOpSymbol(JCTree.Tag.BITOR,syms.booleanType);
        notSymbol = findUnaryOpSymbol(JCTree.Tag.NOT,syms.booleanType);
        objecteqSymbol = findBinOpSymbol(JCTree.Tag.EQ,syms.objectType);
        objectneSymbol = findBinOpSymbol(JCTree.Tag.NE,syms.objectType);
        booleqSymbol = findBinOpSymbol(JCTree.Tag.EQ,syms.booleanType);
        boolneSymbol = findBinOpSymbol(JCTree.Tag.NE,syms.booleanType); 
        intminusSymbol = findBinOpSymbol(JCTree.Tag.MINUS,syms.intType); // subtract
        intplusSymbol = findBinOpSymbol(JCTree.Tag.PLUS,syms.intType); // binary add
        intmultiplySymbol = findBinOpSymbol(JCTree.Tag.MUL,syms.intType);
        intdivideSymbol = findBinOpSymbol(JCTree.Tag.DIV,syms.intType);
        inteqSymbol = findBinOpSymbol(JCTree.Tag.EQ,syms.intType);
        intneqSymbol = findBinOpSymbol(JCTree.Tag.NE,syms.intType);
        intgtSymbol = findBinOpSymbol(JCTree.Tag.GT,syms.intType);
        intltSymbol = findBinOpSymbol(JCTree.Tag.LT,syms.intType);
        intleSymbol = findBinOpSymbol(JCTree.Tag.LE,syms.intType);
        longleSymbol = findBinOpSymbol(JCTree.Tag.LE,syms.longType);
        longltSymbol = findBinOpSymbol(JCTree.Tag.LT,syms.longType);
        longeqSymbol = findBinOpSymbol(JCTree.Tag.EQ,syms.longType);
        longminusSymbol = findBinOpSymbol(JCTree.Tag.MINUS,syms.longType);
        longplusSymbol = findBinOpSymbol(JCTree.Tag.PLUS,syms.longType);
        longmultiplySymbol = findBinOpSymbol(JCTree.Tag.MUL,syms.longType);
        longdivideSymbol = findBinOpSymbol(JCTree.Tag.DIV,syms.longType);
        trueLit = makeLit(0,syms.booleanType,1);
        falseLit = makeLit(0,syms.booleanType,0);
        zero = makeLit(0,syms.intType,0);
        one = makeLit(0,syms.intType,1);
        longzero = makeLit(0,syms.longType,Long.valueOf(0L));
        longone = makeLit(0,syms.longType,Long.valueOf(1L));
        nullLit = makeLit(0,syms.botType, null);
        maxIntLit = makeLit(0,syms.intType,Integer.MAX_VALUE);

       // assertionFailureClass = reader.enterClass(names.fromString(utilsClassQualifiedName+"$JmlAssertionFailure"));
        
        this.resultName = attr.resultName;
        this.caughtException = names.fromString("_JML$$$caughtException");   // FIXME - do we need this?
        this.TYPEName = names.fromString("TYPE");

    }
    
    JCIdent utilsClassIdent() {
        if (utilsClassIdent == null) {

            Name utilsName = names.fromString(utilsClassQualifiedName); // flatname
            utilsClassIdent = factory.Ident(utilsName);  // FIXME - should this be some sort of Qualified Ident - a simple Ident seems to work
            utilsClassIdent.type = utilsClass().type; // ident containing flatname
            utilsClassIdent.sym = utilsClassIdent.type.tsym;
            
        }
        return utilsClassIdent;
    }
    
    JCIdent runtimeClassIdent(String qname) {
        {

            Name utilsName = names.fromString(qname); // flatname
            utilsClassIdent = factory.Ident(utilsName);  // FIXME - should this be some sort of Qualified Ident - a simple Ident seems to work
            utilsClassIdent.type = utilsClass().type; // ident containing flatname
            utilsClassIdent.sym = utilsClassIdent.type.tsym;
            return utilsClassIdent;
        }
    }
    
    ClassSymbol utilsClass() {
        if (utilsClass == null) {
            ClassReader reader = ClassReader.instance(context);

            Name utilsName = names.fromString(utilsClassQualifiedName); // flatname
            utilsClass = reader.enterClass(utilsName);
            
        }
        return utilsClass;
    }
    
    ClassSymbol runtimeClass(String qname) {
        {
            ClassReader reader = ClassReader.instance(context);

            Name utilsName = names.fromString(qname); // flatname
            return reader.enterClass(utilsName);
            
        }
    }
    
    /** This sets the end position of newnode to be the same as that of srcnode;
     * the nodes are assumed to reference the same source file, which is the current source file. */
    public void copyEndPosition(JCTree newnode, JCTree srcnode) {
        EndPosTable z = log.currentSource().getEndPosTable();
        try {
        if (z != null) {
        	int end = srcnode.getEndPosition(z);
        	z.storeEnd(newnode, end);
        }
        } catch (StackOverflowError e) {
            Utils.debugOut().println();
        }
    }
    
    public OperatorSymbol findBinOpSymbol(JCTree.Tag optag, Type bothtype) {
    	return findBinOpSymbol(optag, bothtype, bothtype);
    }


    /** Finds the Symbol for the operator given an optag (e.g. JCTree.Tag.AND) and an
     * argument type.  Note that for object equality, the argument type must be
     * Object, not another reference class - better to use makeEqObject in that
     * case.
     * @param optag the optag of the builtin operator, e.g. JCTree.Tag.AND
     * @param argtype the argument type
     * @return the symbol of the operator
     */
    public OperatorSymbol findBinOpSymbol(JCTree.Tag optag, Type lhstype, Type rhstype) {
//    	try {
        	OperatorSymbol sym = operators.resolveBinary(null, optag, lhstype, rhstype);
    		if (sym != null) return sym;
//    	} catch (Exception e) {
//    		System.out.println("FBOPSYM " + e);
//    		// fall through
//    	}
		throw new JmlInternalException("The operation symbol " + Pretty.operatorName(optag) + " for type " + lhstype + " " + rhstype + " could not be resolved");
    }
    
    public OperatorSymbol findUnaryOpSymbol(JCTree.Tag optag, Type argtype) {
    	try {
    		OperatorSymbol sym = operators.resolveUnary(null, optag, argtype);
    		if (sym != null) return sym;
    	} catch (Exception e) {
    		Utils.debugOut().println("FUOPSYM " + e);
    		// fall through
    	}
        throw new JmlInternalException("The operation symbol " + Pretty.operatorName(optag) + " for type " + argtype + " could not be resolved");
    }
    
    // FIXME - duplicated in JmlAssertionAdder
    protected Type unboxedType(Type t) {
        Type tt = types.unboxedType(t);
        if (tt == Type.noType) tt = t;
        return tt;
    }

    
    /** Returns an attributed AST for "org.jmlspecs.runtime.Utils.<methodName>" */
    public JCFieldAccess findUtilsMethod(int pos, String methodName) {
        Name n = names.fromString(methodName);
        // Presumes there is just one method with the given name - no overloading
        // by argument type
        try {
            Symbol ms = utilsClass().members().findFirst(n);
            if (ms == null) {
                throw new JmlInternalException("Method " + methodName + " not found in Utils");
            }
            JCFieldAccess m = factory.Select(utilsClassIdent(),n);
            m.pos = pos;
            m.sym = ms;
            m.type = m.sym.type;
            return m;
        } catch (Exception e) {
            utils.error("jml.internal", "Exception on forming a call to " + methodName);
            Utils.conditionalPrintStack(e);
            return null;
        }
    }
    
    /** Returns an attributed AST for "org.jmlspecs.runtime.Utils.<methodName>" */
    public JCFieldAccess findRuntimeMethod(int pos, String methodName) {
        Name n = names.fromString(methodName);
        // Presumes there is just one method with the given name - no overloading
        // by argument type
        try {
            Symbol ms = runtimeClass("org.jmlspecs.runtime.internal.TYPE").members().findFirst(n);
            if (ms == null) {
                throw new JmlInternalException("Method " + methodName + " not found in runtime");
            }
            JCFieldAccess m = factory.Select(runtimeClassIdent("org.jmlspecs.runtime.internal.TYPE"),n);
            m.pos = pos;
            m.sym = ms;
            m.type = m.sym.type;
            return m;
        } catch (Exception e) {
            utils.error("jml.internal", "Exception on forming a call to " + methodName);
            Utils.conditionalPrintStack(e);
            return null;
        }
    }
    
    // FIXME - use TreeInfo.symbol() instead?
    public Symbol getSym(JCTree tree) {
        if (tree instanceof JCMethodInvocation) tree = ((JCMethodInvocation)tree).meth;
        if (tree instanceof JCIdent id) {
            return id.sym;
        } else if (tree instanceof JCFieldAccess fa) {
            return fa.sym;
        } else {
            return null;
        }
    }
    

    // FIXME _ document; does this work correctly for this and super?
    /** Returns true if the argument is a reference type name (e.g., A or tt.A)
     * rather than an identifier for a variable or field or other
     * kind of expression.
     */
    public boolean isATypeTree(JCExpression tree) {
        if (tree instanceof JCIdent) { 
            Name n = ((JCIdent)tree).name;
            if (n == names._this || n == names._super) return false; // this (and super I think) are ClassSymbol, not VarSymbol
            return !(((JCIdent)tree).sym instanceof VarSymbol);
        }
        if (tree instanceof JCFieldAccess) {
            return !(((JCFieldAccess)tree).sym instanceof VarSymbol);
        }
        if (tree instanceof JCTree.JCTypeApply) return true;
        return false;
    }


    /** Makes an attributed JCTree for a class literal corresponding to the given type. */
    public JCExpression makeType(int pos, Type type) {
        // factory.Type does produce an attributed tree - after all we start knowing the type
        JCExpression tree = factory.at(pos).Type(type);
        tree.type = type;
//        // Need to replace any <?> with a new type variable
//        replaceQuestionMarks(tree);
        return tree;
    }
    
    public JCExpression makeType(DiagnosticPosition pos, Type type) {
        // factory.Type does produce an attributed tree - after all we start knowing the type
        JCExpression tree = factory.at(pos).Type(type);
        tree.type = type;
//        // Need to replace any <?> with a new type variable
//        replaceQuestionMarks(tree);
        return tree;
    }
    
    public JCIdent makeThis(DiagnosticPosition pos, Symbol sym) {
    	JCIdent id = factory.at(pos).Ident(names._this);
    	id.sym = sym;
    	id.type = sym.type;
    	return id;
    }
    
//    public void replaceQuestionMarks(JCExpression tree) {
//        if (!(tree instanceof JCTypeApply)) return;
//        List<JCExpression> args = ((JCTypeApply)tree).arguments;
//        while (args != null) {
//            if (args.head instanceof JCTypeApply) replaceQuestionMarks(args.head);
//            if (args.head instanceof JCWildcard) {
//                if (args.head.toString().equals("?")) {
//                    args.head = factory.TypeVar
//                }
//            }
//            args = args.tail;
//        }
//    }
    
    /** Make an attributed tree representing a literal - NOT FOR BOOLEAN or CHARACTER values.
     *  @param pos        The node position
     *  @param type       The literal's type. (syms.botType for null)
     *  @param value      The literal's value; use 0 or 1 for Boolean; use an int for char literals.
     */
    public JCLiteral makeLit(int pos, Type type, Object value) {
        var tag = type.getTag();
        if (tag == TypeTag.BYTE || tag == TypeTag.SHORT) tag = TypeTag.INT;
        if (tag == TypeTag.CLASS) {
            type = syms.stringType;             
            var t = type.constType(value);
            return factory.at(pos).Literal(tag, value).setType(t);
        } else {
            var t = syms.typeOfTag[tag.ordinal()].constType(value);
            var lit = factory.at(pos).Literal(tag, value).setType(t);
            return lit;
        }
    }
    
    public JCLiteral makeLit(DiagnosticPosition pos, Type type, Object value) {
        var tag = type.getTag();
        if (tag == TypeTag.BYTE || tag == TypeTag.SHORT) tag = TypeTag.INT;
        if (tag == TypeTag.CLASS) {
            type = syms.stringType;             
            var t = type.constType(value);
            return factory.at(pos).Literal(tag, value).setType(t);
        } else {
            var t = syms.typeOfTag[tag.ordinal()].constType(value);
            var lit = factory.at(pos).Literal(tag, value).setType(t);
            return lit;
        }
    }
    
    public JCExpression makeBigintLit(int pos, int v) {
        return makeIntLiteral(pos, v);
        //return factory.TypeCast(JmlTypes.instance(context).BIGINT, e);
    }
    
    /** Returns true if the argument is a boolean Literal with value true */
    public boolean isNullLit(JCTree tree) {
        if (tree == nullLit) return true;
        if (tree instanceof JCLiteral lit && lit.value == null) return true;
        return false;
    }
    
    /** Returns true if the argument is a boolean Literal with value true */
    public boolean isTrueLit(JCTree tree) {
        if (tree == trueLit) return true;
        if (tree instanceof JmlLblExpression lbl) {
            tree = lbl.expression;
        }
        if (!(tree instanceof JCLiteral)) return false;
        if (((JCLiteral)tree).typetag != TypeTag.BOOLEAN) return false;
        return (Boolean)((JCLiteral)tree).getValue();
    }
    
    /** Returns true if the argument is a boolean Literal with value true */
    public boolean isFalseLit(JCTree tree) {
        if (tree == falseLit) return true;
        if (tree instanceof JmlLblExpression lbl) {
            tree = lbl.expression;
        }
        if (tree instanceof JCLiteral lit) {
            if (lit.typetag == TypeTag.BOOLEAN && !(Boolean)lit.getValue()) return true;
            return false;
        }
        return false;
    }
    
    /** Makes an attributed AST that is a copy of a given literal AST,
     * but with the new position. */
    public JCLiteral makeDuplicateLiteral(DiagnosticPosition pos, JCLiteral lit) {
        // Note that lit.typetag can be different from lit.type.tag - e.g for null values
        JCLiteral r = factory.at(pos).Literal(lit.typetag, lit.value).setType(lit.type);
        if (r.getValue() == null && r.type != syms.botType) { // This check is just because null sometimes has a Object type, and that causes problems in RAC
            r.type = syms.botType;  // FIXME - ti seems a bug that this should ever be needed
        }
        return r;
    }
    
    public JCLiteral makeDuplicateLiteral(int pos, JCLiteral lit) {
        // Note that lit.typetag can be different from lit.type.tag - e.g for null values
        JCLiteral r = factory.at(pos).Literal(lit.typetag, lit.value).setType(lit.type);
        if (r.getValue() == null && r.type != syms.botType) { // This check is just because null sometimes has a Object type, and that causes problems in RAC
            r.type = syms.botType;  // FIXME - ti seems a bug that this should ever be needed
        }
        return r;
    }
    
    /** Make an attributed tree representing an integer literal. */
    public JCLiteral makeIntLiteral(int pos, int value) {
    	var t = syms.typeOfTag[TypeTag.INT.ordinal()].constType(value);
    	return factory.at(pos).Literal(TypeTag.INT, value).setType(t);
    }

    /** Make an attributed tree representing an integer literal. */
    public JCLiteral makeIntLiteral(DiagnosticPosition pos, int value) {
    	var t = syms.typeOfTag[TypeTag.INT.ordinal()].constType(value);
        return factory.at(pos).Literal(TypeTag.INT, value).setType(t);
    }

    /** Make an attributed tree representing an long literal. */
    public JCLiteral makeLongLiteral(int pos, long value) {
        return factory.at(pos).Literal(TypeTag.LONG, value).setType(syms.longType.constType(value));
    }

    /** Make an attributed tree representing an long literal. */
    public JCLiteral makeLongLiteral(DiagnosticPosition pos, long value) {
        return factory.at(pos).Literal(TypeTag.LONG, value).setType(syms.longType.constType(value));
    }

    /** Make an attributed tree representing a null literal. */
    public JCLiteral makeNullLiteral(int pos) {
        return makeDuplicateLiteral(pos,nullLit);
    }

    /** Make an attributed tree representing a null literal. */
    public JCLiteral makeNullLiteral(DiagnosticPosition pos) {
        return makeDuplicateLiteral(pos,nullLit);
    }

    /** Makes a constant boolean literal AST node.
     * @param pos the position to use for the node
     * @param value the boolean value of the constant node
     * @return the AST node
     */
    public JCLiteral makeBooleanLiteral(int pos, boolean value) {
        int v = value?1:0;
        JCLiteral r = factory.at(pos).Literal(TypeTag.BOOLEAN,v);
        r.type = syms.booleanType.constType(v);
        return r;
    }

    public JCLiteral makeBooleanLiteral(DiagnosticPosition pos, boolean value) {
        int v = value?1:0;
        JCLiteral r = factory.at(pos).Literal(TypeTag.BOOLEAN,v);
        r.type = syms.booleanType.constType(v);
        return r;
    }

    /** Makes a constant String literal AST node.
     * @param pos the position to use for the node
     * @param value the String value of the constant node
     * @return the AST node
     */
    public JCLiteral makeStringLiteral(int pos, String value) {
        JCLiteral r = factory.at(pos).Literal(TypeTag.CLASS,value);
        r.type = syms.stringType.constType(value);
        return r;
    }

    /** Makes a constant char literal AST node.
     * @param pos the position to use for the node
     * @param value the char value of the constant node
     * @return the AST node
     */
    public JCLiteral makeCharLiteral(int pos, char value) {
        JCLiteral r = factory.at(pos).Literal(TypeTag.CHAR,(int)value);
        r.type = syms.charType.constType(value);
        return r;
    }

    protected JCFieldAccess findStaticField(DiagnosticPosition pos, Type t, String fieldName) {
        var n = names.fromString(fieldName);
        var iter = t.tsym.members().getSymbolsByName(n).iterator();
        if (!iter.hasNext()) {
            log.error(pos.getPreferredPosition(), "jml.internal", "Field is not found in the OpenJML library: " + t + "." + fieldName);
            return null; // does not return
        } else {
            Symbol ms = iter.next();
            JCFieldAccess m = factory.at(pos).Select(factory.Ident(t.tsym), n);
            m.sym = ms;
            m.type = m.sym.type;
            return m;
        }
        
    }

    private final java.util.Set<String> racMethodsChecked = new java.util.HashSet<>();

    /** RAC calls empty(), eq and ne of a user-defined JML primitive type (#848). Returns whether the type declares the
     *  named method with the given parameter types; reports, once per method, an error if it is missing and a warning
     *  if it is not public. */
    public boolean checkRacMethod(DiagnosticPosition pos, Type type, String name, boolean isStatic, Type res, Type... params) {
        MethodSymbol found = null;
        for (var s: type.tsym.members().getSymbolsByName(names.fromString(name), s -> s instanceof MethodSymbol)) {
            var ps = ((MethodSymbol)s).params();
            if (ps.size() != params.length) continue;
            int k = 0;
            for (var p: ps) if (p.type.tsym != params[k++].tsym) { k = -1; break; }
            if (k >= 0) { found = (MethodSymbol)s; break; }
        }
        String sig = name + "(" + Arrays.stream(params).map(Type::toString).collect(java.util.stream.Collectors.joining(",")) + ")";
        if (racMethodsChecked.add(type.tsym + "." + sig)) {
            if (found == null) {
                utils.error(pos, "jml.message", "RAC requires the JML primitive type " + type + " to declare public "
                        + (isStatic ? "static " : "") + res + " " + sig);
            } else if ((found.flags() & PUBLIC) == 0) {
                utils.warning(pos, "jml.message", "RAC expects " + type + "." + sig + " of a JML primitive type to be public");
            }
        }
        return found != null;
    }

    /** Make a zero-equivalent constant node of the given type
     * @param type the type of the node, e.g. syms.intType
     * @return the AST node
     */ 
    public JCExpression makeZeroEquivalentLit(DiagnosticPosition dpos, Type type) {
        int pos = dpos.getPreferredPosition();
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        var BIGINT = JmlPrimitiveTypes.bigintTypeKind.getType(context);
        var REAL = JmlPrimitiveTypes.realTypeKind.getType(context);
        var STRING = JmlPrimitiveTypes.stringTypeKind.getType(context);
        var ARRAY = JmlPrimitiveTypes.arrayTypeKind.getSymbol(context);
        if (types.isJmlType(type)) {
            var emp = names.fromString("empty"); // NOT the same as names.empty!
            if (type.tsym == BIGINT.tsym) {
                JCExpression e = utils.rac ? makeMethodInvocation(dpos, makeType(dpos, BIGINT), names.of, zero)
                        : makeTypeCast(dpos, type, zero);
                e.type = BIGINT;
                return e;

            } else if (type.tsym == REAL.tsym) {
                JCExpression e = makeLit(pos,syms.doubleType,0.0);  // FIXME - user a real 0?
                e = utils.rac ? makeMethodInvocation(dpos, makeType(dpos, REAL), names.of, zero)
                        : makeTypeCast(dpos, type, e);
                e.type = REAL;
                return e;

            } else if (type.tsym == TYPE.tsym) {
                // FIXME - could call empty?
                JCExpression ty = makeType(dpos, type);
                return makeMethodInvocation(dpos, ty, names.of, makeDotClass(dpos.getPreferredPosition(), syms.objectType));

            } else {
                // These all call empty()
                // FIXME - calling empty is fine for RAC, but does it work for ESC?
                var ct = (ClassType)type;
                if (types.isUserJmlType(type) && !checkRacMethod(dpos, type, "empty", true, type)) {
                    var e = makeNullLiteral(dpos); // an error was reported
                    e.type = type;
                    return e;
                }
                if (ct.getTypeArguments().size() == 0) {
                    JCMethodInvocation call = makeMethodInvocation(dpos, makeType(dpos, type), emp);
                    return call;
                } else {
                    ListBuffer<JCExpression> targs = new ListBuffer<>();
                    for (var tt: ct.getTypeArguments()) targs.add(makeType(dpos, tt));
                    JCMethodInvocation call = makeMethodInvocation(dpos, makeType(dpos, type), emp);
                    call.typeargs = targs.toList();
                    call.type = type;
                    return call;
                }
            }           
        } else {
        switch (type.getTag()) {
            case CHAR:
                return makeLit(pos,type,0); // Character literal requires an int value
            case LONG:
                return makeLit(pos,type,(long)0);
            case SHORT:
                return makeLit(pos,syms.intType,0); // Boolean literal requires an int value
            case BYTE:
                return makeLit(pos,syms.intType,0); // Boolean literal requires an int value
            case INT:
            case BOOLEAN:
                return makeLit(pos,type,0); // Boolean literal requires an int value
            case FLOAT:
                return makeLit(pos,type,0.0f);
            case DOUBLE:
                return makeLit(pos,type,0.0);
            case CLASS:
            case ARRAY:
            default:
                return makeNullLiteral(pos);
        }
        }
    }

    // FIXME - the following method appears to be misnamed

    /** Makes an AST for a primitive type literal, e.g. "int"
     * @param s the text string corresponding to the type
     * @return the AST
     */
    public JCExpression makePrimitiveClassLiteralExpression(String s) {
        Name n = names.fromString(s); // FIXME - pass in a Name?
        // The following only ever loads the class once, despite multiple calls
        Type type = ClassReader.instance(context).enterClass(n).type; // TODO - don't call instance all the time
        JCIdent id = factory.Ident(n);
        id.pos = Position.NOPOS;
        id.type = type;
        id.sym = type.tsym;
        JCFieldAccess f = factory.Select(id,TYPEName);
        f.pos = Position.NOPOS;
        f.type = syms.classType;
        f.sym = type.tsym.members().findFirst(TYPEName);
        return f;
    }


    /** Makes a new AST for an identifier that references the given symbol
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCIdent makeIdent(int pos, Symbol sym) {
        JCIdent id = factory.at(pos).Ident(sym);
        // id.type is set in Ident
        return id;
    }
    
    /** Makes a new AST for an identifier that references the given symbol
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCIdent makeIdent(/*@ nullable */ DiagnosticPosition pos, Symbol sym) {
        JCIdent id = factory.at(pos == null ? Position.NOPOS: pos.getPreferredPosition()).Ident(sym);
        // id.type is set in Ident
        return id;
    }
    
    /** Makes a new AST for an identifier that references the given symbol
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCIdent makeIdent(int pos, Name name, Symbol sym) {
        JCIdent id = sym != null ? factory.Ident(sym) : factory.Ident(name);
        id.name = name;
        id.pos = pos;
        // id.type is set in Ident, if sym is not null
        return id;
    }
    
    /** Makes a new AST and VarSymbol for an identifier with the given name and type
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCIdent makeIdent(int pos, String name, Type type) {
        VarSymbol sym = makeVarSymbol(0,names.fromString(name),type,pos);
        return makeIdent(pos,sym);
    }
      
    /** Makes an AST for a field selection (attributed)
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCFieldAccess makeSelect(int pos, JCExpression lhs, Symbol sym) {
        JCFieldAccess fa = factory.Select(lhs, sym.name);
        fa.pos = pos;
        fa.type = sym.type;
        fa.sym = sym;
        return fa;
    }

    /** Makes an AST for a field selection (attributed)
     * @param sym the symbol for which to make an identifier
     * @return the AST
     */ 
    public JCFieldAccess makeSelect(int pos, JCExpression lhs, Name name) {
        JCFieldAccess fa = factory.Select(lhs, name);
        fa.pos = pos;
        fa.type = null;
        fa.sym = null;
        return fa;
    }


    /** Makes an attributed assignment expression; the expression type is the type of the lhs. */
    public JCAssign makeAssign(int pos, JCExpression lhs, JCExpression rhs) {
        JCAssign tree = factory.at(pos).Assign(lhs, rhs);
        tree.type = lhs.type;
        return tree;
    }
    
    /** Makes an attributed assignment expression; the expression type is the type of the lhs. */
    public JCExpressionStatement makeAssignStat(int pos, JCExpression lhs, JCExpression rhs) {
        JCAssign tree = factory.at(pos).Assign(lhs, rhs);
        tree.type = lhs.type;
        return factory.Exec(tree);
    }
    
    /** Makes an attributed assignment-op expression; the expression type is the type of the lhs. */
    public JCAssignOp makeAssignOp(int pos, JCTree.Tag op, JCExpression lhs, JCExpression rhs) {
        JCAssignOp asn = factory.at(pos).Assignop(op, lhs, rhs);
        asn.setType(lhs.type);
        asn.operator = findBinOpSymbol(op.noAssignOp(),asn.lhs.type);
        return asn;
    }

    /** Makes a JML assume statement */
    public JmlStatementExpr makeAssume(DiagnosticPosition pos, Label label, JCExpression expr) {
        JmlStatementExpr e = factory.at(pos).JmlStatementExpr(assumeID, assumeClause, label, expr);
        e.associatedPos = Position.NOPOS;
        e.associatedSource = null;
        return e;
    }

    /** Makes a JML assert statement */
    public JmlStatementExpr makeAssert(DiagnosticPosition pos, Label label, JCExpression expr) {
        JmlStatementExpr e = factory.at(pos).JmlStatementExpr(assertID, assertClause, label, expr);
        e.associatedPos = Position.NOPOS;
        e.associatedSource = null;
        return e;
    }

    /** Returns the larger type of two numeric types;
     * not appropriate for Boolean types */
    public Type maxType(Type lhs, Type rhs) {
        // Note: getTag().ordinal() is not relaible
        TypeTag ltag = lhs.getTag();
        TypeTag rtag = rhs.getTag();
        var REAL = JmlPrimitiveTypes.realTypeKind.getSymbol(context);
        var BIGINT = JmlPrimitiveTypes.bigintTypeKind.getSymbol(context);
        if (lhs.tsym == REAL) return lhs;
        if (rhs.tsym == REAL) return rhs;
        if (lhs.tsym == BIGINT) {
            if (rtag == TypeTag.DOUBLE || rtag == TypeTag.FLOAT) return REAL.type;
            return lhs;
        }
        if (rhs.tsym == BIGINT) {
            if (ltag == TypeTag.DOUBLE || ltag == TypeTag.FLOAT) return REAL.type;
            return rhs;
        }
        // We cannot just reuse the left or right type, because those might be types with constant values
        if (ltag == TypeTag.DOUBLE) return syms.doubleType;
        if (rtag == TypeTag.DOUBLE) return syms.doubleType;
        if (ltag == TypeTag.FLOAT && rtag == TypeTag.LONG) return syms.doubleType;
        if (ltag == TypeTag.LONG && rtag == TypeTag.FLOAT) return syms.doubleType;
        if (ltag == TypeTag.FLOAT || rtag == TypeTag.FLOAT) return syms.floatType;
        if (ltag == TypeTag.LONG || rtag == TypeTag.LONG) return syms.longType;
        if (ltag == TypeTag.INT || rtag == TypeTag.INT) return syms.intType;
        // char is unsigned, so neither it nor byte or short holds all values of the other: Java promotes to int (#1018)
        if ((ltag == TypeTag.CHAR && (rtag == TypeTag.BYTE || rtag == TypeTag.SHORT))
                || (rtag == TypeTag.CHAR && (ltag == TypeTag.BYTE || ltag == TypeTag.SHORT))) return syms.intType;
        if (ltag == TypeTag.SHORT || rtag == TypeTag.SHORT) return syms.shortType;
        if (ltag == TypeTag.CHAR || rtag == TypeTag.CHAR) return syms.charType;
        if (ltag == TypeTag.BYTE || rtag == TypeTag.BYTE) return syms.byteType;
        return lhs; // Only if non-numeric types, such as boolean
    }
    
    public boolean isIntegral(TypeTag tag) {
        return tag == TypeTag.INT || tag.ordinal() <= TypeTag.LONG.ordinal();
    }
    
    
    public Type opType(Type lhs, Type rhs) {
        Type lhsu = unboxedType(lhs);
        Type rhsu = unboxedType(rhs);
        if (lhsu.getTag() == TypeTag.BOOLEAN) return syms.booleanType;
        var BIGINT = JmlPrimitiveTypes.bigintTypeKind.getType(context);
        var REAL = JmlPrimitiveTypes.realTypeKind.getType(context);
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        if (lhsu.tsym == syms.stringType.tsym || rhsu.tsym == syms.stringType.tsym) return syms.stringType;
        if (lhs.tsym == REAL.tsym || rhs.tsym == REAL.tsym) return REAL;
        if (lhsu.tsym == BIGINT.tsym || rhsu.tsym == BIGINT.tsym) return BIGINT;
        if (lhsu.tsym == TYPE.tsym || rhsu.tsym == TYPE.tsym) return TYPE;
        if (!lhsu.isPrimitive() || !rhsu.isPrimitive()) return syms.objectType;
        TypeTag ltag = lhsu.getTag();
        TypeTag rtag = rhsu.getTag();
        
        if (ltag == TypeTag.DOUBLE) return lhs;
        if (rtag == TypeTag.DOUBLE) return rhs;
        if (ltag == TypeTag.FLOAT) return lhs;
        if (rtag == TypeTag.FLOAT) return rhs;
        if (ltag == TypeTag.LONG) return lhs;
        if (rtag == TypeTag.LONG) return rhs;
        return syms.intType;
    }
    
    /** Makes a Java unary operator node; it may be constant-folded
     * @param pos the pseudo source code location of the node
     * @param optag the unary operator, e.g. JCTree.Tag.NOT, JCTree.Tag.NEG, JCTree.Tag.COMPL, ...
     * @param expr the argument expression
     * @return the new node
     */
    public JCExpression makeUnary(DiagnosticPosition pos, JCTree.Tag optag, JCExpression expr) {
        JCUnary e = factory.at(pos).Unary(optag,expr);
        e.operator = findUnaryOpSymbol(optag,expr.type);
        e.type = e.operator.type.getReturnType();
        copyEndPosition(e,expr);
        return e;
    }
    public JCExpression makeUnary(int pos, JCTree.Tag optag, JCExpression expr) {
        JCUnary e = factory.at(pos).Unary(optag,expr);
        e.operator = findUnaryOpSymbol(optag,expr.type);
        e.type = e.operator.type.getReturnType();
        copyEndPosition(e,expr);
        return e;
    }

    /** Makes a Java unary operator node, to be used when the opsymbol is
     * already known.
     * @param pos the pseudo source code location of the node
     * @param optag the unary operator, e.g. JCTree.NOT, JCTree.NEG, JCTree.COMPL, ...
     * @param opsymbol the symbol corresponding to the optag
     * @param expr the argument expression
     * @return the new node
     */
    public JCExpression makeUnary(int pos, JCTree.Tag optag, Symbol.OperatorSymbol opsymbol, JCExpression expr) {
        JCUnary e = factory.at(pos).Unary(optag,expr);
        e.operator = opsymbol;
        e.type = e.operator.type.getReturnType();
        if (expr.type.getTag() == TypeTag.NONE) e.type = expr.type; // For \bigint and \real operations
        copyEndPosition(e,expr);
        return e;
    }

    /** Make an attributed unary NOT(!) expression
     *  @param pos    The position at which to put the new AST.
     *  @param arg    The operator's argument.
     */
    public JCExpression makeNot(JCExpression arg) {
        return makeUnary(arg,JCTree.Tag.NOT,arg);
    }
    public JCExpression makeNot(DiagnosticPosition pos, JCExpression arg) {
        return makeUnary(pos,JCTree.Tag.NOT,arg);
    }
    public JCExpression makeNot(int pos, JCExpression arg) {
        return makeUnary(pos,JCTree.Tag.NOT,arg);
    }
    public JCExpression makeNotSimp(JCExpression arg) {
        if (isTrueLit(arg)) return makeBooleanLiteral(arg,false);
        else if (isFalseLit(arg)) return makeBooleanLiteral(arg,true);
        else return makeUnary(arg,JCTree.Tag.NOT,arg);
    }
    public JCExpression makeNotSimp(DiagnosticPosition pos, JCExpression arg) {
        if (isTrueLit(arg)) return makeBooleanLiteral(pos,false);
        else if (isFalseLit(arg)) return makeBooleanLiteral(pos,true);
        else return makeUnary(pos,JCTree.Tag.NOT,arg);
    }
    public JCExpression makeNotSimp(int pos, JCExpression arg) {
        if (isTrueLit(arg)) return makeBooleanLiteral(pos,false);
        else if (isFalseLit(arg)) return makeBooleanLiteral(pos,true);
        else return makeUnary(pos,JCTree.Tag.NOT,arg);
    }

    /** Make an attributed binary expression.
     *  @param pos      The pseudo-position at which to place the node
     *  @param optag    The operator's operation tag (e.g. JCTree.PLUS).
     *  @param opSymbol The symbol for the operation
     *  @param lhs      The operator's left argument.
     *  @param rhs      The operator's right argument.
     */
    public JCBinary makeBinary(DiagnosticPosition pos, JCTree.Tag optag, Symbol.OperatorSymbol opSymbol, JCExpression lhs, JCExpression rhs) {
        JCBinary tree = factory.at(pos).Binary(optag, lhs, rhs);
        tree.operator = opSymbol;
        tree.type = tree.operator.type.getReturnType();
        //copyEndPosition(tree,rhs);
        return tree;
    }
    
    public JCBinary makeBinary(int pos, JCTree.Tag optag, Symbol.OperatorSymbol opSymbol, JCExpression lhs, JCExpression rhs) {
        JCBinary tree = factory.at(pos).Binary(optag, lhs, rhs);
        tree.operator = opSymbol;
        tree.type = tree.operator.type.getReturnType();
        if (tree.type == null) {
        	utils.note(true, "Unexpected null type: " + optag + " " + opSymbol + " " + tree);
        	if (optag == JCTree.Tag.EQ || optag == JCTree.Tag.NE) tree.type = syms.booleanType; 
        }
        //copyEndPosition(tree,rhs);
        return tree;
    }
    
    public JCExpression makeBinarySimp(DiagnosticPosition pos, JCTree.Tag optag, JCExpression lhs, JCExpression rhs) {
        if (optag == JCTree.Tag.OR) return makeOrSimp(pos.getStartPosition(), lhs, rhs);
        if (optag == JCTree.Tag.AND) return makeAndSimp(pos.getStartPosition(), lhs, rhs);
        return makeBinary(pos, optag,  lhs, rhs);
    }
    
    public JCBinary makeIntLe(DiagnosticPosition pos, JCExpression lo, JCExpression hi) {
        return makeBinary(pos, JCTree.Tag.LE, intleSymbol, lo, hi);
    }

    public JCBinary makeIntLt(DiagnosticPosition pos, JCExpression lo, JCExpression hi) {
        return makeBinary(pos, JCTree.Tag.LT, intltSymbol, lo, hi);
    }

//    public JCExpression makeBinarySimp(int pos, JCTree.Tag optag, JCExpression lhs, JCExpression rhs) {
//        if (optag == JCTree.Tag.OR) return makeOrSimp(pos, lhs, rhs);
//        if (optag == JCTree.Tag.AND) return makeAndSimp(pos, lhs, rhs);
//        return makeBinary(pos, optag,  lhs, rhs);
//    }


    /** Makes an attributed Java binary operator node (with boolean result)
     * @param pos the pseudo source code location of the node
     * @param optag the binary operator (producing a boolean result), e.g. JCTree.EQ
     * @param lhs the left-hand expression
     * @param rhs the right-hand expression
     * @return the new node
     */
    public JCExpression makeTrBinary(DiagnosticPosition pos, JCTree.Tag optag, JCExpression lhs, JCExpression rhs) {
        if (utils.rac && (types.isJmlType(lhs.type) || types.isJmlType(rhs.type))) {
            String s = "";
            if (types.isSameType(lhs.type, JmlPrimitiveTypes.bigintTypeKind.getType(context))) s = JmlPrimitiveTypes.bigintTypeKind.opName(optag);
            else if (types.isSameType(lhs.type, JmlPrimitiveTypes.realTypeKind.getType(context))) s = JmlPrimitiveTypes.realTypeKind.opName(optag);
            else if (types.isSameType(rhs.type, JmlPrimitiveTypes.bigintTypeKind.getType(context))) s = JmlPrimitiveTypes.bigintTypeKind.opName(optag);
            else if (types.isSameType(rhs.type, JmlPrimitiveTypes.realTypeKind.getType(context))) s = JmlPrimitiveTypes.realTypeKind.opName(optag);
            return makeMethodInvocation(pos, lhs, s, rhs);
        } else {
            return makeBinary(pos,optag,findBinOpSymbol(optag,opType(lhs.type.baseType(),rhs.type.baseType())),lhs,rhs);
        }
        
    }
    public JCBinary makeBinary(DiagnosticPosition pos, JCTree.Tag optag, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,optag,identityOperator(findBinOpSymbol(optag,opType(lhs.type.baseType(),rhs.type.baseType()))),lhs,rhs);
    }
    // FIXME - we need these to be the operator for the converted types
    public JCBinary makeBinary(int pos, JCTree.Tag optag, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,optag,identityOperator(findBinOpSymbol(optag,opType(lhs.type.baseType(),rhs.type.baseType()))),lhs,rhs);
    }
    
//    public /*@ nullable */ String opname(Type t, JCTree.Tag tag) {
//        JmlTypes jmltypes = JmlTypes.instance(context);
//        String prefix = t == JmlPrimitiveTypes.bigintTypeKind.getType(context)) ? "bigint_" 
//                : jmltypes.isJmlTypeOrRep(t, JmlPrimitiveTypes.realTypeKind.getType(context)) ? "real_" : null;
//        String suffix = null;
//        switch (tag) {
//            case LE: suffix = "le"; break;
//            case LT: suffix = "lt"; break;
//            case GE: suffix = "ge"; break;
//            case GT: suffix = "gt"; break;
//            case EQ: suffix = "eq"; break;
//            case NE: suffix = "ne"; break;
//        }
//        if (prefix == null || suffix == null) {
//            return null;
//        } else {
//            return prefix + suffix;
//        }
//    }


    public JCExpression invMethodCall(JCExpression receiver, JmlTree.JmlTypeClauseExpr clause) {
        Name n;
        if (clause.clauseType == org.jmlspecs.openjml.ext.TypeExprClauseExtension.invariantClause) {
            n = names.fromString(Strings.makeInvariantMethodName(clause));
        } else if (clause.clauseType == org.jmlspecs.openjml.ext.TypeExprClauseExtension.initiallyClause) {
            n = names.fromString(Strings.makeInitiallyMethodName(clause));
        } else {
            return null;
        }
        boolean isStatic = (clause.modifiers.flags & Flags.STATIC) != 0;
        JCExpression call;
        if (isStatic) {
            var callident = factory.at(clause).Ident(n);
            callident.type = clause.racmethod.type;
            callident.sym = clause.racmethod.sym;
            call = callident;
            
        } else {
            var callsel = factory.at(clause).Select(receiver, n);
            callsel.type = clause.racmethod.type;
            callsel.sym = clause.racmethod.sym;
            call = callsel;
        }
        JCTree.JCMethodInvocation app = factory.at(clause).Apply(List.<JCExpression>nil(), call, List.<JCExpression>nil());
        app.setType(syms.booleanType);
        return app;
    }
    /** Produces an Equality AST node; presumes that the lhs and rhs have the 
     * same type.
     * @param pos the position of the node
     * @param lhs the left argument
     * @param rhs the right argument
     * @return the AST
     */
    public JCBinary makeEquality(int pos, JCExpression lhs, JCExpression rhs) {
        JCBinary tree = factory.at(pos).Binary(JCTree.Tag.EQ, lhs, rhs);
        Type t = lhs.type;
        if (t.isPrimitive() && TypeTag.SHORT.ordinal() >= t.getTag().ordinal()) t = syms.intType;   // Perhaps should just presume the types are the same
        tree.operator = identityOperator(findBinOpSymbol(JCTree.Tag.EQ, t, t));
        tree.type = syms.booleanType;
        return tree;
    }

    /** Copies of the float and double == and != operator symbols. ESC gives a source == or != on float or double
     * one of these, and translates it with IEEE equality (fp.eq) when using the SMT FloatingPoint theory; every
     * other floating-point equality (e.g. one for an assignment) means identity, the SMT =. The copies keep the
     * name, type and opcode, so they act as the original operators elsewhere. */
    private final java.util.Map<Symbol.OperatorSymbol,Symbol.OperatorSymbol> ieeeOperators = new java.util.HashMap<>();

    /** The IEEE-equality copy of op (see ieeeOperators) */
    public Symbol.OperatorSymbol ieeeOperator(Symbol.OperatorSymbol op) {
        if (ieeeOperators.containsValue(op)) return op;
        return ieeeOperators.computeIfAbsent(op, o -> new Symbol.OperatorSymbol(o.name, o.type, o.opcode, o.owner));
    }

    /** Whether op is an IEEE-equality operator symbol made by ieeeOperator */
    public boolean isIEEEOperator(Symbol op) {
        return op instanceof Symbol.OperatorSymbol os && ieeeOperators.containsValue(os);
    }

    /** Maps the symbol of each logical function that ESC makes for a pure method to that method */
    public final java.util.Map<Symbol,Symbol.MethodSymbol> calleeOriginals = new java.util.HashMap<>();

    /** Copies of the float and double == and != operator symbols, for equalities made here (e.g. by makeEquality):
     * these mean identity even when ESC converts them as it does source expressions (see ieeeOperators) */
    private final java.util.Map<Symbol.OperatorSymbol,Symbol.OperatorSymbol> identityOperators = new java.util.HashMap<>();

    /** The identity-equality copy of op, if op is == or != on float or double; otherwise op */
    public Symbol.OperatorSymbol identityOperator(Symbol.OperatorSymbol op) {
        if (op == null || identityOperators.containsValue(op)) return op;
        if (op.name != names.fromString("==") && op.name != names.fromString("!=")) return op;
        TypeTag t = op.type.getParameterTypes().head.getTag();
        if (t != TypeTag.FLOAT && t != TypeTag.DOUBLE) return op;
        return identityOperators.computeIfAbsent(op, o -> new Symbol.OperatorSymbol(o.name, o.type, o.opcode, o.owner));
    }

    /** Whether op is an identity-equality operator symbol made by identityOperator */
    public boolean isIdentityOperator(Symbol op) {
        return op instanceof Symbol.OperatorSymbol os && identityOperators.containsValue(os);
    }

    /** Makes a JML binary operator node (with boolean result)
     * @param pos the pseudo source code location of the node
     * @param op the binary operator (producing a boolean result), e.g. JmlToken.IMPLIES
     * @param lhs the left-hand expression
     * @param rhs the right-hand expression
     * @return the new node
     */
    public JmlBinary makeJmlBinary(int pos, org.jmlspecs.openjml.ext.Operators.Operator op, JCExpression lhs, JCExpression rhs) {
        JmlBinary e = factory.at(pos).JmlBinary(op,lhs,rhs);
        e.type = syms.booleanType;
        copyEndPosition(e,rhs);
        return e;
    }

    public JCConditional makeConditional(int pos, JCExpression cond, JCExpression trueexpr, JCExpression falseexpr) {
        JCConditional e = factory.at(pos).Conditional(cond,trueexpr,falseexpr);
        e.type = trueexpr.type;
        copyEndPosition(e,falseexpr);
        return e;
    }

    /** Makes an attributed AST for a short-circuit boolean AND expression */
    public JCExpression makeAnd(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs, JCExpression ... more) {
        // At least one rhs, so that a call without a position, makeAnd(a,b), does not compile: a JCExpression is
        // also a DiagnosticPosition, and that call would silently drop a (#1024)
        lhs = makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,rhs);
        for (JCExpression r: more) {
            lhs = makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,r);
        }
        return lhs;
    }
    public JCExpression makeAnd(int pos, JCExpression lhs, JCExpression rhs, JCExpression ... more) {
        // At least one rhs, so that a call without a position, makeAnd(a,b), does not compile: a JCExpression is
        // also a DiagnosticPosition, and that call would silently drop a (#1024)
        lhs = makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,rhs);
        for (JCExpression r: more) {
            lhs = makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,r);
        }
        return lhs;
    }

    /** Makes an attributed AST for a short-circuit boolean AND expression, simplifying literal true or false */
    public JCExpression makeAndSimp(int pos, JCExpression lhs, JCExpression rhs) {
        if (lhs == null) return rhs;
        if (rhs == null || isTrueLit(rhs) || isFalseLit(lhs)) return lhs;
        if (isTrueLit(lhs) || isFalseLit(rhs)) return rhs;
        return makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,rhs);
    }

    /** Makes an attributed AST for a short-circuit boolean AND expression, simplifying literal true or false */
    public JCExpression makeAndSimp(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        if (lhs == null || isTrueLit(lhs)) return rhs;
        if (rhs == null || isTrueLit(rhs) || isFalseLit(lhs)) return lhs;
        if (isFalseLit(rhs)) return rhs;
        return makeBinary(pos,JCTree.Tag.AND,andSymbol,lhs,rhs);
    }

    /** Makes an attributed AST for a short-circuit boolean OR expression */
    public JCExpression makeOr(int pos, JCExpression lhs, JCExpression rhs, JCExpression ... more) {
        // At least one rhs, so that a call without a position, makeOr(a,b), does not compile: a JCExpression is
        // also a DiagnosticPosition, and that call would silently drop a (#1024)
        lhs = makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,rhs);
        for (JCExpression r: more) {
            lhs = makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,r);
        }
        return lhs;
    }

    /** Makes an attributed AST for a short-circuit boolean OR expression */
    public JCExpression makeOr(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs, JCExpression ... more) {
        // At least one rhs, so that a call without a position, makeOr(a,b), does not compile: a JCExpression is
        // also a DiagnosticPosition, and that call would silently drop a (#1024)
        lhs = makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,rhs);
        for (JCExpression r: more) {
            lhs = makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,r);
        }
        return lhs;
    }

    /** Makes an attributed AST for a short-circuit boolean OR expression, simplifying literal true or false */
    public JCExpression makeOrSimp(int pos, JCExpression lhs, JCExpression rhs) {
        if (rhs == null) return lhs;
        if (lhs == null || isFalseLit(lhs) || isTrueLit(rhs)) return rhs;
        if (isFalseLit(rhs) || isTrueLit(lhs)) return lhs;
        return makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,rhs);
    }

    /** Makes an attributed AST for a short-circuit boolean OR expression, simplifying literal true or false */
    public JCExpression makeOrSimp(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        if (lhs == null) return rhs;
        if (rhs == null || isFalseLit(rhs) || isTrueLit(lhs)) return lhs;
        if (isFalseLit(lhs) || isTrueLit(rhs)) return rhs;
        return makeBinary(pos,JCTree.Tag.OR,orSymbol,lhs,rhs);
    }

    /** Makes an attributed attributed AST for a non-short-circuit boolean AND expression */
    public JCExpression makeBitAnd(int pos, JCExpression lhs, JCExpression ... rhs) {
        for (JCExpression r: rhs) {
            lhs = makeBinary(pos,JCTree.Tag.BITAND,bitandSymbol,lhs,r);
        }
        return lhs;
    }

    /** Makes an attributed attributed AST for a non-short-circuit boolean AND expression */
    public JCExpression makeBitAndSimp(int pos, JCExpression lhs, JCExpression rhs) {
        if (lhs == null || isTrueLit(lhs)) return rhs;
        if (rhs == null || isTrueLit(rhs)) return lhs;
        return makeBinary(pos,JCTree.Tag.BITAND,bitandSymbol,lhs,rhs);
    }

    /** Makes an attributed attributed AST for a non-short-circuit boolean OR expression */
    public JCExpression makeBitOr(int pos, JCExpression lhs, JCExpression ... rhs) {
        for (JCExpression r: rhs) {
            lhs = makeBinary(pos,JCTree.Tag.BITOR,bitorSymbol,lhs,r);
        }
        return lhs;
    }

    public boolean isLiteral(JCExpression e) {
        if (e instanceof JCLiteral) return true;
        return null != typeLiteral(e);
    }
    
    public boolean isLiteralRec(JCExpression e) {
        if (e instanceof JCLiteral) return true;
        if (e instanceof JCUnary p) return isLiteralRec(p.arg);
        if (e instanceof JCParens p) return isLiteralRec(p.expr);
        if (e instanceof JCTypeCast cast) return isLiteralRec(cast.expr);
        return false;
    }

    public Number integralLiteral(JCExpression e) {
        if (e instanceof JCLiteral lit) {
            if (lit.value instanceof Number number && types.isAnyIntegral(lit.type))
                return number;
        }
        return null;
    }

    public Number floatingLiteral(JCExpression e) {
        if (e instanceof JCLiteral lit) {
            if (lit.value instanceof Double d) return d;
            if (lit.value instanceof Float f) return f;
        }
        return null;
    }

    public Type typeLiteral(JCExpression e) {
        if (e instanceof JmlMethodInvocation lit) {
            if (lit.kind == typelcKind)
                return lit.args.head.type;
        }
        return null;
    }

    public Boolean booleanLiteral(JCExpression e) {
        if (e instanceof JCLiteral lit) {
            if (lit.value instanceof Boolean b) return b;
            if (e.type.baseType() == syms.booleanType && lit.value instanceof Integer i) return 0 != i;
        }
        return null;
    }

//    /** Makes an attributed AST for a non-short-circuit boolean OR expression */
//    public JCExpression makeBitOrSimp(int pos, JCExpression lhs, JCExpression ... rhs) {
//        for (JCExpression r: rhs) {
//            Boolean bl = booleanLiteral(lhs);
//            if (bl != null) {
//                if (bl) return lhs;
//                else { lhs = r; continue; }
//            }
//            Boolean b = booleanLiteral(r);
//            if (b != null) {
//                if (b) return r;
//                else continue;
//            }
//            lhs = makeBinary(pos,JCTree.Tag.BITOR,bitorSymbol,lhs,r);
//        }
//        return lhs;
//    }

    public JCExpression makeBitOrSimp(DiagnosticPosition pos, JCExpression lhs, JCExpression ... rhs) {
        for (JCExpression r: rhs) {
            Boolean bl = booleanLiteral(lhs);
            if (bl != null) {
                if (bl) return lhs;
                else { lhs = r; continue; }
            }
            Boolean b = booleanLiteral(r);
            if (b != null) {
                if (b) return r;
                else continue;
            }
            lhs = makeBinary(pos,JCTree.Tag.BITOR,bitorSymbol,lhs,r);
        }
        return lhs;
    }

    /** Makes an attributed AST for the Java equivalent of a JML IMPLIES expression */
    public JCExpression makeImplies(int pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.OR,orSymbol,
                makeNot(pos,lhs), rhs);
    }

    /** Makes an attributed AST for the Java equivalent of a JML IMPLIES expression */
    public JCExpression makeImplies(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.OR,orSymbol,
                makeNot(pos,lhs), rhs);
    }

//    /** Makes an attributed AST for the Java equivalent of a JML IMPLIES expression */
//    public JCExpression makeImpliesSimp(int pos, JCExpression lhs, JCExpression rhs) {
//        if (isTrueLit(lhs) || isTrueLit(rhs)) return rhs;
//        else if (isFalseLit(lhs)) return makeBooleanLiteral(pos,true);
//        else if (isTrueLit(rhs)) return makeNot(pos,lhs);
//        return makeBinary(pos,JCTree.Tag.OR,orSymbol,
//                makeNot(pos,lhs), rhs);
//    }

    /** Makes an attributed AST for the Java equivalent of a JML IMPLIES expression */
    public JCExpression makeImpliesSimp(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        if (lhs == null) return rhs;
        if (isTrueLit(lhs) || isTrueLit(rhs)) return rhs;
        else if (isFalseLit(lhs)) return makeBooleanLiteral(pos,true);
        else if (isTrueLit(rhs)) return makeNot(pos,lhs);
        return makeBinary(pos,JCTree.Tag.OR,orSymbol,
                makeNot(pos,lhs), rhs);
    }

    /** Makes an attributed AST for a reference equality (==) expression */
    public JCBinary makeEqObject(int pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.EQ,objecteqSymbol,lhs, rhs);
    }

    /** Makes an attributed AST for a reference equality (==) expression */
    public JCBinary makeEqObject(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.EQ,objecteqSymbol,lhs, rhs);
    }

    /** Makes an attributed AST for a reference inequality (!=) expression */
    public JCBinary makeNeqObject(int pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.NE,objectneSymbol,lhs, rhs);
    }
    
    /** Makes an attributed AST for a reference inequality (!=) expression */
    public JCBinary makeNeqObject(DiagnosticPosition pos, JCExpression lhs, JCExpression rhs) {
        return makeBinary(pos,JCTree.Tag.NE,objectneSymbol,lhs, rhs);
    }
    
    /** Makes an attributed AST for a reference inequality (!=) expression */
    public JCBinary makeNotNull(int pos, JCExpression lhs) {
        return makeBinary(pos,JCTree.Tag.NE,objectneSymbol,lhs, makeNullLiteral(pos));
    }
    
    /** Makes an attributed AST for a reference inequality (!=) expression */
    public JCBinary makeNotNull(DiagnosticPosition pos, JCExpression lhs) {
        return makeBinary(pos,JCTree.Tag.NE,objectneSymbol,lhs, makeNullLiteral(pos));
    }
    
    /** Makes an attributed AST for a reference inequality (!=) expression */
    public JCBinary makeEqNull(int pos, JCExpression lhs) {
        return makeBinary(pos,JCTree.Tag.EQ,objecteqSymbol,lhs, makeNullLiteral(pos));
    }
    
    /** Makes an attributed AST for the length operation on an array. */
    public JCFieldAccess makeLength(DiagnosticPosition pos, JCExpression array) {
        JCFieldAccess fa = factory.at(pos).Select(array, syms.lengthVar);
        fa.type = syms.intType;
        return fa;
    }

    /** Makes an attributed AST for the length operation on an array less 1. */
    public JCExpression makeLengthM1(DiagnosticPosition pos, JCExpression array) {
        JCFieldAccess fa = factory.at(pos).Select(array, syms.lengthVar);
        if (utils.rac) fa.type = syms.intType;
        else fa.type = JmlPrimitiveTypes.bigintTypeKind.getType(context);
        return makeBinary(pos, JCTree.Tag.MINUS, fa, one); // FIXME Perhaps have to make this a BIGINT 1
    }

//    /** Makes the AST for a catch block; the name of the exception variable is
//     * that of the 'caughtException' name defined in the constructor; the catch
//     * block itself is initialized with no statements; the type of the exception
//     * is java.lang.Exception.
//     * @param owner the symbol of the enclosing method
//     * @return the new AST
//     */
//    public JCCatch makeCatcher(Symbol owner) {
//        return makeCatcher(owner,syms.exceptionType);
//    }
    
    /** Makes the AST for a catch block; the name of the exception variable is
     * that of the 'caughtException' name defined in the constructor; the catch
     * block itself is initialized with no statements.
     * @param owner  TBD
     * @param exceptionType the type of the exception caught in the statement
     * @return the new AST
     */
    public JCCatch makeCatcher(Symbol owner, Type exceptionType) {
        JCVariableDecl v = makeVarDef(exceptionType,caughtException,owner,Position.NOPOS);
        return factory.at(Position.NOPOS).Catch(v,factory.Block(0,List.<JCStatement>nil()));
    }

    /** Makes an AST for an int variable declaration with initialization and no
     * modifiers and no position.
     * @param name the name of the new variable
     * @param initializer  the (possibly null) initializer expression
     * @param owner the owner of the declaration (e.g. a method or a class)
     * @return the new AST
     */
    public JCVariableDecl makeIntVarDef(Name name, JCExpression initializer, Symbol owner) {
        Type type = syms.intType;
        JCExpression tid = factory.Type(type); // sets tid.type
        tid.pos = Position.NOPOS;
        JCModifiers mods = factory.at(Position.NOPOS).Modifiers(0);
        JCVariableDecl d = factory.VarDef(mods,name,tid,initializer);
        VarSymbol v =
            new VarSymbol(0, d.name, type, owner);
        d.pos = Position.NOPOS;
        d.sym = v;
        d.type = type;
        return d;
    }
    
    // FIXME - might be a problem having no owner
    /** Creates a new VarSymbol with the given name and type and modifier flags 
     * (and no owner);
     * the declaration position is 'pos'. */
    public VarSymbol makeVarSymbol(long flags, /*@non_null*/ Name name, /*@non_null*/ Type type, int pos) {
        VarSymbol v = new VarSymbol(flags,name,type.baseType(),null); // FIXME - explain why baseType is needed
        v.pos = pos;
        return v;
    }
    


    /** Makes a new variable declaration for new helper variables in the AST translation;
     * a new VarSymbol is also created in conjunction with the variable; the variable
     * is created with no modifiers and no owner.
     * @param name the variable name, as it might be used in program text
     * @param type the variable type
     * @param init the initialization expression as it would appear in a declaration (null for no initialization)
     * @param pos the pseudo source code location for the new node
     * @return a new JCVariableDecl node
     */
    public JCVariableDecl makeVariableDecl(Name name, Type type, /*@nullable*/ JCExpression init, int pos) {
        VarSymbol vsym = new VarSymbol(0, name, type.baseType(), null);
        vsym.pos = pos;
        JCVariableDecl decl = factory.at(pos).VarDef(vsym,init);
        return decl;
    }

    /** Makes an attributed variable declaration along with a new VarSymbol (which is not 
     * put into the symbol table); the declaration has no modifiers; it is
     * initialized to a zero-equivalent value; no position set.
     * @param type  the type of the new variable (should be an attributed AST)
     * @param name  the name of the new variable
     * @param owner the owner of the new variable (e.g. a MethodSymbol or ClassSymbol)
     * @return the AST for the declaration
     */
    public JCVariableDecl makeVarDefZeroInit(JCExpression type, Name name, Symbol owner) {
        int flags = 0;
        JCModifiers mods = factory.at(Position.NOPOS).Modifiers(0);
        JCExpression zeroEquiv = makeZeroEquivalentLit(type,type.type);
        JCVariableDecl d = factory.VarDef(mods,name,type,zeroEquiv);
        VarSymbol v =
            new VarSymbol(flags, d.name, d.vartype.type.baseType(), owner);
        v.pos = Position.NOPOS;
        d.pos = Position.NOPOS;
        d.sym = v;
        d.type = type.type;
        return d;
    }


    /** Makes an attributed variable declaration for the given VarSymbol; 
     * the declaration has no modifiers; position
     * is set to that of the init expression.
     */
    public JCVariableDecl makeVariableDecl(VarSymbol var, /*@nullable*/ JCExpression init) {
        JCVariableDecl d = factory.VarDef(var,init);
        if (init != null) d.pos = init.pos;
        return d;
    }

    /** Makes an attributed variable declaration along with a new VarSymbol (which is not 
     * put into the symbol table); the declaration has no modifiers; position
     * is set to that of the init expression.
     * @param type  the type of the new variable
     * @param name  the name of the new variable
     * @param owner the owner of the new variable (e.g. a MethodSymbol or ClassSymbol)
     * @param init  the initialization expression for the new AST
     * @return the AST for the declaration
     */
    public JCVariableDecl makeVarDef(Type type, Name name, Symbol owner, /*@non_null*/ JCExpression init) {
        int modifierFlags = 0;
        // We use type.baseType() here to remove any constType in case the 
        // expression the type came from is a literal. This made the difference 
        // in making the racnew2.testLblConst test work.
        // TODO - figure out why - something in code generation
        VarSymbol v = new VarSymbol(modifierFlags, name, type.baseType(), owner);
        v.pos = init.getStartPosition();
        JCVariableDecl d = factory.VarDef(v,init);
        d.pos = v.pos;
        return d;
    }

    public JCVariableDecl makeVarDefWithSym(VarSymbol v, /*@non_null*/ JCExpression init) {
        JCVariableDecl d = factory.VarDef(v,init);
        d.pos = v.pos;
        return d;
    }

    public JCVariableDecl makeStaticVarDef(Type type, Name name, Symbol owner, /*@non_null*/ JCExpression init) {
        int modifierFlags = Flags.STATIC;
        // We use type.baseType() here to remove any constType in case the 
        // expression the type came from is a literal. This made the difference 
        // in making the racnew2.testLblConst test work.
        // TODO - figure out why - something in code generation
        VarSymbol v = new VarSymbol(modifierFlags, name, type.baseType(), owner);
        v.pos = init.getStartPosition();
        JCVariableDecl d = factory.VarDef(v,init);
        d.pos = v.pos;
        return d;
    }

    /** Makes an attributed variable declaration along with a new VarSymbol (which is not 
     * put into the symbol table); the declaration has no modifiers and no initialization.
     * @param type  the type of the new variable
     * @param name  the name of the new variable
     * @param owner the owner of the new variable (e.g. a MethodSymbol or ClassSymbol)
     * @param pos   the position to set
     * @return the AST for the declaration
     */
    public JCVariableDecl makeVarDef(Type type, Name name, Symbol owner, int pos) {
        return makeVarDef(type, name, owner, 0, pos);
    }
    
    public JCVariableDecl makeVarDef(Type type, Name name, Symbol owner, long modifierFlags, int pos) {
        VarSymbol v = new VarSymbol(modifierFlags, name, type, owner);
        v.pos = pos;
        JCVariableDecl d = factory.VarDef(v,null);
        d.pos = pos;
        return d;
    }
    
    public JCVariableDecl makeDupDecl(JCVariableDecl decl, MethodSymbol owner, Name newname, int pos) {
        JCVariableDecl newdecl = makeVarDef(decl.type, newname, owner, decl.mods.flags, pos);
        newdecl.mods.annotations = decl.mods.annotations;
        newdecl.sym.setAttributes(decl.sym);
        return newdecl;
    }
    
   
    /** Makes an \old expression */
    public JCMethodInvocation makeOld(DiagnosticPosition pos, JCExpression arg) {
        JmlMethodInvocation m;
        m = factory.at(pos).JmlMethodInvocation(oldKind, List.<JCExpression>of(arg));
        m.type = arg.type;
        m.kind = oldKind;
        return m;
    }
    
    /** Makes an \old expression */
    public JCMethodInvocation makeOld(DiagnosticPosition pos, JCExpression arg, Name label) {
        JmlMethodInvocation m;
        JCIdent id = factory.at(pos).Ident(label);
        m = factory.at(pos).JmlMethodInvocation(oldKind, List.<JCExpression>of(arg, id));
        m.type = arg.type;
        m.kind = oldKind;
        return m;
    }
    
    public JCMethodInvocation makeOld(DiagnosticPosition pos, JCExpression arg, JmlAssertionAdder.LabelProperties labelprop) {
        JmlMethodInvocation m;
        JCIdent id = makeIdent(pos.getStartPosition(), labelprop.name,null);
        m = factory.at(pos).JmlMethodInvocation(oldKind, List.<JCExpression>of(arg,id));
        m.labelProperties = labelprop;
        m.type = arg.type;
        m.kind = oldKind;
        return m;
    }
    
    public JCMethodInvocation makeOld(JCExpression arg) {
        return makeOld(arg,arg);
    }

    public JCMethodInvocation makeOld(JCExpression arg, Name label) {
        return label == null ? makeOld(arg.pos(),arg) : makeOld(arg,arg,label);
    }

   
    /** Makes a \past expression */
    public JCMethodInvocation makePast(int pos, JCExpression arg, JCIdent label) {
        JCMethodInvocation m;
        if (label.toString().isEmpty()) {
            m = factory.JmlMethodInvocation(pastKind, List.<JCExpression>of(arg));
        } else {
            JCIdent id = factory.at(pos).Ident(label.name);
            id.type = null; // Should never refer to the label's type
            id.sym = null; // Should never refer to the label's symbol
            m = factory.JmlMethodInvocation(pastKind, List.<JCExpression>of(arg, id));
        }
        m.type = arg.type;
        return m;
    }
    
    public JCExpression makeThrownPredicate(DiagnosticPosition pos, JCIdent exceptionId, JCMethodDecl methodDecl) {
        JCExpression rex = makeType(pos.getPreferredPosition(),syms.runtimeExceptionType);
        JCExpression condd = factory.at(pos).TypeTest(exceptionId, rex).setType(syms.booleanType);
        for (JCExpression ex: methodDecl.thrown) {
            if (pos == null) pos = ex.pos();
            JCExpression tc = factory.at(ex.pos()).TypeTest(exceptionId, ex).setType(syms.booleanType);
            condd = makeOr(ex.pos, condd, tc);
        }
        return condd;
    }
   
    /** This makes an expressions stating that the Java throws predicate is adhered to; that is,
     * the exceptionId is an instance of RuntimeException or one of the listed exception types.
     * @param pos
     * @param exceptionId
     * @param sym
     * @return
     */
    public JCExpression makeThrownPredicate(DiagnosticPosition pos, JCIdent exceptionId, MethodSymbol sym) {
        int p = pos.getPreferredPosition();
        JCExpression rex = makeType(p,syms.runtimeExceptionType);
//        JCExpression ex = makeType(p,syms.exceptionType);
        JCExpression condd = factory.at(pos).TypeTest(exceptionId, rex).setType(syms.booleanType);
//        JCExpression conde = factory.at(pos).TypeTest(exceptionId, ex).setType(syms.booleanType);
//        condd = makeAnd(p,condd,conde); // FIXME - why this redundancy?
        for (Type t: sym.getThrownTypes()) {
            JCExpression tc = factory.at(pos).TypeTest(exceptionId, makeType(p,t)).setType(syms.booleanType);
            condd = makeOr(p, condd, tc);
        }
        return condd;
    }
   
    /** Makes a Java method invocation using the given MethodSymbol, on the given receiver,
     * with the given arguments, at the given position; no varargs, no typeargs.
     */
    public JCMethodInvocation makeMethodInvocation(DiagnosticPosition pos, JCExpression receiver, MethodSymbol sym, JCExpression ... args) {
        JCExpression meth = factory.at(pos).Ident(sym);
        if (receiver != null) meth = makeSelect(pos.getPreferredPosition(), receiver, sym);
        List<JCExpression> nargs;
        if (args.length == 0) {
            nargs = List.<JCExpression>nil();
        } else {
            ListBuffer<JCExpression> a = new ListBuffer<JCExpression>();
            for (JCExpression arg: args) a.add(arg);
            nargs = a.toList();
        }
        JCMethodInvocation call = factory.at(pos).Apply(List.<JCExpression>nil(), meth, nargs);
        call.type = sym.type.getReturnType();
        call.varargsElement = null;
        return call;
    }
    
    public JCMethodInvocation makeMethodInvocation(DiagnosticPosition pos, JCExpression receiver, MethodSymbol sym, List<JCExpression> nargs) {
        JCExpression meth = factory.at(pos).Ident(sym);
        if (receiver != null) meth = makeSelect(pos.getPreferredPosition(), receiver, sym);
        JCMethodInvocation call = factory.at(pos).Apply(List.<JCExpression>nil(), meth, nargs);
        call.type = sym.type.getReturnType();
        call.varargsElement = null;
        return call;
    }
    
    public JCMethodInvocation makeMethodInvocation(DiagnosticPosition pos, JCExpression receiver, Name name, JCExpression ... nargs) {
        // FIXME - I don't think the members() call gets superclass/interface methods
        // FIXME - this just needs to match methods that the translation builds in and needs to call in the runtime library, 
        // particularly including in the classes that implement JML types
        boolean print = false; // name.toString().contains("append");
        var ts = receiver.type.tsym;
        String s = "\tFor " + receiver.type + " " + (nargs.length==0? "" : (nargs[0].type.toString() + " ...")) + "\n";
        try {
            Scope sc = ts.members();
            if (sc == null || print) Utils.debugOut().println("MMI  " + receiver + " " + receiver.type + " " + name + " " + sc);
            MethodSymbol exactMatch = null;
            MethodSymbol exactMatchWithVarargs = null;
            var iter = sc.getSymbolsByName(name).iterator();
            if (iter.hasNext()) {
                Symbol sym = iter.next();
                if (!iter.hasNext() && sym instanceof MethodSymbol ms) {
                    // There is just one symbol -- use it
                    return makeMethodInvocation(pos, receiver, ms, nargs);
                }
            }
            iter = sc.getSymbolsByName(name).iterator();
            x: while (iter.hasNext()) {
                Symbol sym = iter.next();
                s += "\t\t" + sym.toString();
                if (sym instanceof MethodSymbol ms) {
                    boolean isVarArgs = ms.isVarArgs();
                    int nformals = ms.getParameters().size();
                    if (!(isVarArgs ? nargs.length >= nformals-1 : nformals == nargs.length)) continue;
                    if (print) Utils.debugOut().println("MATCHING-A " + ms + " " + java.util.Arrays.toString(nargs));
                    int k = 0;
                    // First try for exact match
                    VarSymbol last = null;
                    for (var p: ms.getParameters()) {
                        last = p;
                        if (isVarArgs && k == nformals-1) break;
                        Type t1 = p.type;
                        Type t2 = nargs[k].type;
                        boolean match = types.isSameType(t2, t1);
                        if (print) Utils.debugOut().println("ARG " + t2 + " " + t1 + " " + match);
                        if (!match && t1.isParameterized() && t2.isParameterized()) {
//                            if (print) System.out.println("DETAILS " + types.isSameType(t2, t1) + " " + 
//                                    // types.isSameType(((Type.ForAll)t1).erasure(), t2.erasure()) + " " + // Need to compare head types
//                                (t1.getTypeArguments().size() > 0 ? t1.getTypeArguments().get(0).isWildcard() : false));
                            if (k == 0 && name == names.of) match = true; //  && t1.getTypeArguments().size() > 0 &&  t1.getTypeArguments().get(0).isWildcard()) match = true;
                        }
                        if (!match) continue x;
                        ++k;
                    }
                    
                    if (!isVarArgs) {
                        exactMatch = ms; 
                    } else {
                        var t1 = ((Type.ArrayType)last.type).getComponentType();
                        if (print) Utils.debugOut().println("MATCHING VARARGS " + t1);
                        while (k < nargs.length) {
                            var t2 = nargs[k].type;
                            if (print) Utils.debugOut().println("   COMP " + t2 + " " + t1 + " " + types.isSameType(t2, t1));
                            if (!types.isSameType(t2, t1)) continue x;
                            ++k;
                        }
                        exactMatchWithVarargs = ms;
                    }
                    if (print) Utils.debugOut().println("  MATCHED? " + ms.owner + " " + ms + " " + exactMatch + " " + exactMatchWithVarargs);
                }
                if (print) Utils.debugOut().println("NOPE ON " + sym);
            }
            if (print) Utils.debugOut().println("  MATCHED?? " + exactMatch + " " + exactMatchWithVarargs);
            if (exactMatch != null) return makeMethodInvocation(pos, receiver, exactMatch, nargs);
            if (exactMatchWithVarargs != null) return makeMethodInvocation(pos, receiver, exactMatchWithVarargs, nargs);
            iter = sc.getSymbolsByName(name).iterator();
            y: while (iter.hasNext()) {
                Symbol sym = iter.next();
                s += "\t\t" + sym.toString();
                if (sym instanceof MethodSymbol ms && ms.getParameters().size() == nargs.length) {
                    if (print) Utils.debugOut().println("MATCHING-B " + ms + " " + java.util.Arrays.toString(nargs));
                    int k = 0;
                    // Then try for matches with implicit conversions
                    for (var p: ms.getParameters()) {
                        var t1 = p.type;
                        var t2 = nargs[k].type;
                        ++k;
                        if (print) Utils.debugOut().println("   COMPX " + t2 + " " + t1+ " " + types.isAssignable(t2, t1));
                        if (t2.tsym != t1.tsym && !types.isAssignable(t2, t1)) continue y; // FIXME - this is first match, not best match
                    }
                    if (print) Utils.debugOut().println("  MATCHED " + ms.owner + " " + ms);
                    return makeMethodInvocation(pos, receiver, ms, nargs);
                }
                if (print) Utils.debugOut().println("NOPE-B ON " + sym);
            }
        } catch (java.util.NoSuchElementException e) {
            // fall through to error message
        }
        Utils.debugOut().println("NO MATCH " + name + " " + receiver + " " + receiver.type + " " + nargs + " " + (nargs.length > 0 ? nargs[0].type.toString() : ""));
        utils.error(pos, "jml.internal", "No method " + name + " with " + nargs.length + " parameters of the requested types found in type " + receiver.type + "\n" + s);
        Utils.dumpStack();
        return null;
    }
    
    public JCExpression makeMinLit(DiagnosticPosition p, Type target) {
        return makeLongLiteral(p.getPreferredPosition(), 
                switch (target.getTag()) {
                    case LONG -> Long.MIN_VALUE;
                    case INT -> Integer.MIN_VALUE;
                    case SHORT -> Short.MIN_VALUE;
                    case CHAR -> Character.MIN_VALUE;
                    case BYTE -> Byte.MIN_VALUE;
                    default -> 0;
                });
    }
    
    public JCExpression makeMaxLit(DiagnosticPosition p, Type target) {
        return makeLongLiteral(p.getPreferredPosition(), 
                switch (target.getTag()) {
                    case LONG -> Long.MAX_VALUE;
                    case INT -> Integer.MAX_VALUE;
                    case SHORT -> Short.MAX_VALUE;
                    case CHAR -> Character.MAX_VALUE;
                    case BYTE -> Byte.MAX_VALUE;
                    default -> 0;
                });
    }
    
    public JCExpression makeRangeCheck(Type target, JCExpression v) {
        JCExpression e1 = makeBinary(v.pos, JCTree.Tag.GE, v, makeMinLit(v, target));
        JCExpression e2 = makeBinary(v.pos, JCTree.Tag.LE, v, makeMaxLit(v, target));
        return makeBitAnd(v.pos, e1, e2);
    }
    
    public JCExpression makeArrayRangeCheck(JCExpression v, JCExpression max) {
        JCExpression e1 = makeBinary(v.pos, JCTree.Tag.LE, makeIntLiteral(v, 0), v);
        JCExpression e2 = makeBinary(v.pos, JCTree.Tag.LE, v, max);
        return makeBitAnd(v.pos, e1, e2);
    }
    
    public JCExpression makeArrayRangeCheckLo(JCExpression v) {
        return makeBinary(v.pos, JCTree.Tag.LE, makeIntLiteral(v, 0), v);
    }
    
    public JCExpression makeArrayRangeCheckHi(JCExpression v, JCExpression arr) {
        return makeBinary(v.pos, JCTree.Tag.LT, v, makeLength(arr,arr));
    }
    
    public JCMethodInvocation makeMethodInvocation(DiagnosticPosition pos, JCExpression receiver, String name, JCExpression ... nargs) {
        return makeMethodInvocation(pos, receiver, names.fromString(name), nargs);
    }
    
    /** Makes a Java method invocation using the given MethodSymbol, on the given receiver,
     * with the given arguments, at the given position; no varargs, no typeargs.
     */
//    public JmlMethodInvocation makeJmlMethodInvocation(DiagnosticPosition pos, JmlTokenKind token, Type type, JCExpression ... args) {
//        ListBuffer<JCExpression> a = new ListBuffer<JCExpression>();
//        a.appendArray(args);
//        JmlMethodInvocation call = factory.at(pos).JmlMethodInvocation(token, a.toList());
//        call.type = type;
//        call.meth = null;
//        call.typeargs = null;
//        call.varargsElement = null;
//        return call;
//    }
    
    public JmlMethodInvocation makeJmlMethodInvocation(DiagnosticPosition pos, IJmlClauseKind token, Type type, JCExpression ... args) {
        ListBuffer<JCExpression> a = new ListBuffer<JCExpression>();
        a.appendArray(args);
        JmlMethodInvocation call = factory.at(pos).JmlMethodInvocation(token, a.toList());
        call.type = type;
        call.meth = null;
        call.typeargs = null;
        call.varargsElement = null;
        return call;
    }
    
    public JmlMethodInvocation makeJmlMethodInvocation(DiagnosticPosition pos, String token, Type type, JCExpression ... args) {
        ListBuffer<JCExpression> a = new ListBuffer<JCExpression>();
        a.appendArray(args);
        JmlMethodInvocation call = factory.at(pos).JmlMethodInvocation(token, a.toList());
        call.type = type;
        call.meth = null;
        call.typeargs = null;
        call.varargsElement = null;
        return call;
    }
    
    public JmlMethodInvocation makeJmlMethodInvocation(DiagnosticPosition pos, IJmlClauseKind token, Type type, List<JCExpression> args) {
        JmlMethodInvocation call = factory.at(pos).JmlMethodInvocation(token, args);
        call.type = type;
        call.meth = null;
        call.typeargs = null;
        call.varargsElement = null;
        return call;
    }
    
    
    // FIXME _ document
    public JmlMethodDecl makeMethodDefNoArg(JCModifiers mods, Name methodName, Type resultType, ClassSymbol ownerClass) {

        MethodType mtype = new MethodType(List.<Type>nil(),resultType,List.<Type>nil(),ownerClass);

        MethodSymbol msym = new MethodSymbol(
                mods.flags, 
                methodName, 
                mtype, 
                ownerClass);

        JmlMethodDecl mdecl = (JmlMethodDecl)factory.MethodDef(
                msym,
                factory.Block(0,List.<JCStatement>nil()));

        ownerClass.members_field.enter(msym);
        return mdecl;
    }
    
    /** Makes a new MethodSymbol, given its various properties */
    public MethodSymbol makeMethodSym(JCModifiers mods, Name methodName, Type resultType, TypeSymbol ownerClass, List<Type> argtypes) {

        MethodType mtype = new MethodType(argtypes,resultType,List.<Type>nil(),ownerClass);

        return new MethodSymbol(
                mods.flags, 
                methodName, 
                mtype, 
                ownerClass);

    }
    
    public JCExpression makeTypeCast(DiagnosticPosition pos, Type type, JCExpression expr) {
        return factory.at(pos).TypeCast(type, expr);
    }
    
    public JCTree.JCInstanceOf makeInstanceOf(int pos, JCExpression expr, JCExpression clazz) {
        if (clazz.toString().equals("\\bigint")) Utils.stop();
        JCTree.JCInstanceOf t = factory.at(pos).TypeTest(expr, clazz);
        t.type = syms.booleanType;
        return t;
    }

    public JCTree.JCInstanceOf makeInstanceOf(int pos, JCExpression expr, Type t) {
        return makeInstanceOf(pos,expr,makeType(pos,t));
    }

    /** Makes a JML \typeof expression, with the given expression as the argument */
    public JCExpression makeTypeof(JCExpression e) {
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        JmlMethodInvocation typeof = factory.at(e.pos).JmlMethodInvocation(typeofKind,e);
        typeof.type = TYPE;
        typeof.kind = typeofKind;
        return typeof;
    }
    
    /** Makes a JML \type expression, with the given expression as the argument */
    public JCExpression makeTypelc(JCExpression e) {
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        //System.out.println("TYPELIT " + e + " " + e.getClass());
        JmlMethodInvocation typeof = factory.at(e.pos).JmlMethodInvocation(typelcKind,e);
        typeof.type = TYPE;
        return typeof;
    }
    
    /** Makes an equivalent of \type(typename) expression, with the given expression as the argument,
        for a Java type name as the argument, and a Java type as a result; applies to simple and array type literals,
        but not to parameterized ones. */
    public JCExpression makeJavaTypelc(JCExpression e) {
        JmlMethodInvocation type = factory.at(e.pos).JmlMethodInvocation(typelcKind,e);
        type.javaType = true;
        type.type = syms.classType;
        return type;
    }
    
    public JCExpression makeElemtype(JCExpression e) {
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        JmlMethodInvocation elem = factory.at(e.pos).JmlMethodInvocation(elemtypeKind,e);
        elem.type = TYPE;
        elem.kind = elemtypeKind;
        return elem;
    }
    
    public JmlMethodInvocation makeSubtypeProper(DiagnosticPosition pos, JCExpression e1, JCExpression e2) {
        JmlMethodInvocation e = factory.at(pos).JmlMethodInvocation(Operators.subtypeofKind,e1,e2);
        //e.token = JmlTokenKind.SUBTYPE_OF;
        e.type = syms.booleanType;
        return e;
    }
    
    public JmlMethodInvocation makeSubtype(DiagnosticPosition pos, JCExpression e1, JCExpression e2) {
        JmlMethodInvocation e = factory.at(pos).JmlMethodInvocation(Operators.subtypeofeqKind,e1,e2);
        //e.token = JmlTokenKind.SUBTYPE_OF;
        e.type = syms.booleanType;
        return e;
    }
    
    public JmlMethodInvocation makeJSubtypeProper(DiagnosticPosition pos, JCExpression e1, JCExpression e2) {
        JmlMethodInvocation e = factory.at(pos).JmlMethodInvocation(Operators.jsubtypeofKind,e1,e2);
        //e.token = JmlTokenKind.JSUBTYPE_OF;
        e.type = syms.booleanType;
        return e;
    }
    
    public JmlMethodInvocation makeJSubtype(DiagnosticPosition pos, JCExpression e1, JCExpression e2) {
        JmlMethodInvocation e = factory.at(pos).JmlMethodInvocation(Operators.jsubtypeofeqKind,e1,e2);
        //e.token = JmlTokenKind.JSUBTYPE_OF;
        e.type = syms.booleanType;
        return e;
    }
    
    /** Returns the AST for ( \typeof(id) == \type(type) && id instanceof 'erasure of type') */
    public JCExpression makeDynamicTypeEquality(DiagnosticPosition pos, JCExpression id, Type type) {
        int p = pos.getPreferredPosition();
        // FIXME - this does not handle intersection types
        if (type instanceof IntersectionClassType) {
//            log.warning(pos,  "jml.message", "Intersection type not handled: " + type.toString());
        }
        
        JCExpression lhs = makeTypeof(id);
        JmlMethodInvocation rhs = factory.at(p).JmlMethodInvocation(typelcKind,makeType(pos,type));
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        rhs.type = TYPE;
        JCExpression expr = makeEqObject(p,lhs,rhs);
        // FIXME - the check below just until unerased types are supported in boogie
        if (true) { // !JmlOption.isOption(context, JmlOption.BOOGIE)) {
            expr = makeAnd(p,expr,
                makeSubtype(pos,lhs,rhs));
            {
                Type t = types.erasure(type);
                if (!t.isPrimitive() && t.getKind() != TypeKind.ARRAY) {
                    JCTree.JCInstanceOf tt = makeInstanceOf(p,id,types.erasure(type));
                    expr = makeAnd(p,tt,expr);
                }
            }
            if (type.getTag() == TypeTag.ARRAY) {
                Type compType = ((Type.ArrayType)type).getComponentType();
                JmlMethodInvocation ct = factory.at(p).JmlMethodInvocation(typelcKind,makeType(pos,compType));
                JCExpression ee = makeTypeof(id);
                JCExpression ea = factory.at(p).JmlMethodInvocation(isarrayKind,ee).setType(syms.booleanType);
                JCExpression e = factory.at(p).JmlMethodInvocation(elemtypeKind,ee);
                e.type = ct.type = TYPE;
                e = makeEqObject(p, e, ct);
                expr = makeAnd(p,expr,makeAnd(p, ea, e));
            }
        }
        
        if (!type.isPrimitive() ) {
            JCExpression ex = makeEqNull(id.pos, id);
            expr = makeOr(p,ex,expr);
        }
        //System.out.println("DTE " + expr);

        return expr;
    }

    // requires id to have a reference type
    /** Returns the AST for id == null || ( \typeof(id) <: \type(type) && id instanceof 'erasure of type') */
    public JCExpression makeDynamicTypeInEquality(DiagnosticPosition pos, JCExpression id, Type type) {
        int p = pos == null ? Position.NOPOS: pos.getPreferredPosition();
        JCExpression nn = makeEqObject(p,id,nullLit);
        
        return makeOr(p,nn,makeNonNullDynamicTypeInEquality(pos, id, type));
    }

    /** As makeDynamicTypeInEquality(pos, id, type) if nullable, else as makeNonNullDynamicTypeInEquality */
    public JCExpression makeDynamicTypeInEquality(DiagnosticPosition pos, JCExpression id, Type type, boolean nullable) {
        return nullable ? makeDynamicTypeInEquality(pos, id, type) : makeNonNullDynamicTypeInEquality(pos, id, type);
    }
    
    /** Returns the AST for \typeof(id) <: \type(type) && id instanceof 'erasure of type' */
    public JCExpression makeNonNullDynamicTypeInEquality(DiagnosticPosition pos, JCExpression id, Type type) {
        var TYPE = JmlPrimitiveTypes.TYPETypeKind.getType(context);
        if (type instanceof IntersectionClassType) {
            IntersectionClassType itype = (IntersectionClassType)type;
            List<Type> ecomp = itype.getExplicitComponents();
            //List<Type> comp = itype.getComponents();// FIXME - not sure how this is different than the above
            JCExpression ee = trueLit;
            for (Type ictype: ecomp) {
                JCExpression e = makeNonNullDynamicTypeInEquality(pos, id, ictype);
                ee = makeAndSimp(pos.getPreferredPosition(), ee,e);
            }
            return ee;
        }
        int p = pos.getPreferredPosition();
        if (type.getKind().isPrimitive()) return trueLit;
        JCExpression lhs = makeTypeof(id); // FIXME - copy?
        JmlMethodInvocation rhs = factory.at(p).JmlMethodInvocation(typelcKind,makeType(pos,type));
        rhs.type = TYPE;
        JCExpression expr = makeSubtype(pos,lhs,rhs);
        {
            if (type.getKind() != TypeKind.ARRAY) {
                JCTree.JCInstanceOf tt = makeInstanceOf(p,id,types.erasure(type));
                expr = makeAnd(p,tt,expr);
                //if (JmlOption.isOption(context, JmlOption.BOOGIE)) expr = tt; // FIXME - just until Boogie handles unerased types
            } else {
                Type comptype = ((Type.ArrayType)type).elemtype;
                JCExpression ee = makeTypeof(id);
                JCExpression ea = factory.at(p).JmlMethodInvocation(isarrayKind,ee).setType(syms.booleanType);
                JCExpression e = makeJmlMethodInvocation(pos,elemtypeKind,ee.type,ee);
                ((JmlMethodInvocation)e).kind = elemtypeKind;
                JmlMethodInvocation tt = factory.at(p).JmlMethodInvocation(typelcKind,makeType(pos,comptype));
                tt.type = TYPE;
                if (comptype.isPrimitive()) e = makeEquality(p,e,tt);
                else e = makeSubtype(pos,e,tt);
                expr = makeAnd(p,expr,makeAnd(p, ea, e));
            }
        }
        //System.out.println("DTNNE " + expr);
        return expr;
    }
    
    /** Creates an AST for an invocation of a (static) method in org.jmlspecs.runtime.Utils,
     * with the given name and arguments.
     * @param pos the node position of the new AST
     * @param methodName the name of the method to call
     * @param args the expressions that are the arguments of the call
     * @return the resulting AST
     */
    public JCMethodInvocation makeUtilsMethodCall(int pos, String methodName, List<JCExpression> args) {
        // presumes the arguments are all properly attributed
        JCFieldAccess meth = findUtilsMethod(pos,methodName);
        ListBuffer<JCExpression> list = new ListBuffer<JCExpression>();
        list.addAll(args);
        JCMethodInvocation call = factory.at(pos).Apply(List.<JCExpression>nil(),meth,list.toList());
        call.type = ((MethodType)meth.type).getReturnType();
        return call;
    }

    public JCMethodInvocation makeRuntimeMethodCall(int pos, String methodName, List<JCExpression> args) {
        // presumes the arguments are all properly attributed
        JCFieldAccess meth = findUtilsMethod(pos,methodName);
        ListBuffer<JCExpression> list = new ListBuffer<JCExpression>();
        list.addAll(args);
        JCMethodInvocation call = factory.at(pos).Apply(List.<JCExpression>nil(),meth,list.toList());
        call.type = ((MethodType)meth.type).getReturnType();
        return call;
    }

    /** Creates an AST for an invocation of a (static) method in org.jmlspecs.runtime.Utils,
     * with the given name and arguments.
     * @param pos the node position of the new AST
     * @param methodName the name of the method to call
     * @param args the expressions that are the arguments of the call
     * @return the resulting AST
     */
    public JCMethodInvocation makeUtilsMethodCall(int pos, String methodName, JCExpression... args) {
        // presumes the arguments are all properly attributed
        factory.at(pos);
        JCFieldAccess meth = findUtilsMethod(pos,methodName);
        ListBuffer<JCExpression> list = new ListBuffer<JCExpression>();
        list.appendArray(args);
        JCMethodInvocation call = factory.Apply(List.<JCExpression>nil(),meth,list.toList());
        if (meth.type instanceof Type.ErrorType) {
        	log.error("esc.incomplete.typechecking",meth.sym.toString());
        	throw new JmlInternalAbort();
        } else if (meth.type instanceof MethodType)
            call.type = ((MethodType)meth.type).getReturnType();
        else
            call.type = ((Type.ForAll)meth.type).getReturnType();
        return call;
    }

    public JCStatement makeUtilsMethodStat(int pos, String methodName, JCExpression... args) {
        JCMethodInvocation m = makeUtilsMethodCall(pos, methodName, args);
        return factory.at(pos).Exec(m);
    }

    public JCExpression copyArray(int pos, JCExpression ad) {
        Type t = ((Type.ArrayType)ad.type).getComponentType(); 
        JCExpression a = null;
        switch (t.getTag()) {
            case INT:
                a = makeUtilsMethodCall(pos,"copyIntArray",ad);
                break;
            case BOOLEAN:
                a = makeUtilsMethodCall(pos,"copyBooleanArray",ad);
                break;
            case CLASS:
                a = makeUtilsMethodCall(pos,"copyArray",ad);
                break;
            case SHORT:
                a = makeUtilsMethodCall(pos,"copyShortArray",ad);
                break;
            case CHAR:
                a = makeUtilsMethodCall(pos,"copyCharArray",ad);
                break;
            case BYTE:
                a = makeUtilsMethodCall(pos,"copyByteArray",ad);
                break;
            case FLOAT:
                a = makeUtilsMethodCall(pos,"copyFloatArray",ad);
                break;
            case DOUBLE:
                a = makeUtilsMethodCall(pos,"copyDoubleArray",ad);
                break;
            default:
                a = null; // FIXME - error
        }
        return a;
    }

    // FIXME - review & document - for ESC
    public JCExpression makeDotClass(int pos, Type type) {
        if (type.tsym instanceof ClassSymbol) type = ((ClassSymbol)type.tsym).erasure(Types.instance(context));
        JCExpression tt = makeType(pos,type);
        JCFieldAccess result = factory.Select(tt,names._class);
        result.pos = pos;
        Type t = syms.classType;
        List<Type> typeargs = List.of(type);
        t = new ClassType(t.getEnclosingType(), typeargs, t.tsym);
        result.sym = new VarSymbol(
            STATIC | PUBLIC | FINAL, names._class, t, type.tsym);
        result.type = result.sym.type;
        return result;
    }

    public JCFieldAccess makeArrayLength(int pos, JCExpression array) {
        JCFieldAccess fa = factory.Select(array, syms.lengthVar);
        fa.pos = pos;
        fa.type = syms.intType;
        return fa;
    }
    
    public JCExpression makeArrayElement(int pos, JCExpression array, JCExpression index) {
        JCExpression e = factory.Indexed(array,  index);
        e.pos = pos;
        if (array.type instanceof Type.ArrayType at) {
            e.type = at.elemtype;
        } else if (array.type.tsym == JmlPrimitiveTypes.stringTypeKind.getType(context).tsym) {
            e.type = syms.charType;
        } else {
            utils.error(array, "jml.internal", "Unknown array type in constructing array element: " + array.type);
        }
        return e;
    }
    
    // FIXME - review & document - translates a type into ESC logic
    public JCExpression trType(int pos, Type type) {
        JCTree tree = factory.at(pos).Type(type);
        return trType(pos,tree);
    }
    
    // FIXME - review & document
    public JCExpression trType(int pos, JCTree type) {
        JCExpression result = null;
        var TYPE = makeType(pos, JmlPrimitiveTypes.TYPETypeKind.getType(context));
        if (type instanceof JCTypeApply) {
            // Convert a literal generic type, e.g. Vector<String>
            // into a function that creates type objects:
            // Utils.makeType(Vector.class,\type(String));
            JCExpression headType = ((JCTypeApply)type).clazz; 
            // t.type is the actual Java type of the head (e.g. java.util.Vector)
            // What we want is a Java class literal
            headType = makeDotClass(type.pos,headType.type);
            ListBuffer<JCExpression> args = new ListBuffer<JCExpression>();
            args.append(headType);
            for (JCExpression tt: ((JCTypeApply)type).arguments) args.append(trType(tt.pos,tt));
            int n = args.size()-1;
            if (n <= 0) {
                result = makeRuntimeMethodCall(pos,"of",args.toList());
            } else {
                // FIXME - we need to make an array argument here.
                result = makeRuntimeMethodCall(pos,"of",args.toList());
            }
        } else if (type instanceof JCIdent) {
            if (type.type instanceof TypeVar) {
                // This is a generic type variable
                result = (JCIdent)type;
                
            } else {
                JCExpression headType = (JCIdent)type; 
                // t.type is the actual Java type of the head (e.g. java.util.Vector)
                // What we want is a Java class literal
                headType = makeDotClass(type.pos,headType.type);
                result = makeMethodInvocation(type, TYPE, "of", headType);
            }
        } else if (type instanceof JCFieldAccess) {
            JCExpression headType = (JCFieldAccess)type; 
            // t.type is the actual Java type of the head (e.g. java.util.Vector)
            // What we want is a Java class literal
            headType = makeDotClass(type.pos,headType.type);
            result = makeMethodInvocation(type, TYPE, "of", headType);
        } else if (type instanceof JCArrayTypeTree) {
            JCExpression headType = (JCArrayTypeTree)type; 
            // t.type is the actual Java type of the head (e.g. java.util.Vector)
            // What we want is a Java class literal
            headType = makeDotClass(type.pos,headType.type);
            result = makeMethodInvocation(type, TYPE, "of", headType);
        } else if (type instanceof JCPrimitiveTypeTree) {
            // FIXME - this does not work
            JCExpression headType = (JCPrimitiveTypeTree)type;
            headType = makeDotClass(type.pos,headType.type);
            result = makeMethodInvocation(type, TYPE, "of", headType);
        } else if (type instanceof JCWildcard) {
            result = (JCWildcard)type; // FIXME - is this right?
        } else {
            log.getWriter(WriterKind.NOTICE).println("NOT IMPLEMENTED (JmlTreeUtils) - " + type.getClass());
            //result = type;
            // Unknown - FIXME - error
        }
        return result;
    }
    
    public JCExpression convertToString(JCExpression that) {
        String n;
        switch(that.type.getTag()) {
            case CLASS:    n = "toStringObject"; break;
            case INT:      n = "toStringInt"; break;
            case LONG:     n = "toStringLong"; break;
            case BOOLEAN:  n = "toStringBoolean"; break;
            case SHORT:    n = "toStringShort"; break;
            case BYTE:     n = "toStringByte"; break;
            case DOUBLE:   n = "toStringDouble"; break;
            case FLOAT:    n = "toStringFloat"; break;
            case CHAR:     n = "toStringChar"; break;
            default:
                utils.warning(that, "jml.internal", "Missing case in Utils.convertToType");
                return null;
        }
        JCExpression e = makeUtilsMethodCall(that.pos,n,that);
        e.type = syms.stringType;
        return e;
    }
    
    public Map<Symbol.TypeSymbol,Type> accumulateTypeInstantiations(List<Type> formals, List<JCExpression> exprs) {
        Map<Symbol.TypeSymbol,Type> map = new java.util.LinkedHashMap<>();
        while (formals.head != null && exprs.head != null) {
            accumulateTypeInstantiations(formals.head, exprs.head.type, map);
            formals = formals.tail;
            exprs = exprs.tail;
        }
        if (formals.head != null || exprs.head != null) {
            log.error("jml.internal","Mismatch in number of arguments in accumulateTypeInstantiations");
        }
        return map;
    }
    
    public void accumulateTypeInstantiations(Type formal, Type targetType, Map<Symbol.TypeSymbol,Type> map) {
        if (formal instanceof TypeVar) {
            map.put(((TypeVar)formal).tsym, targetType);
            return;
        }
        if (formal instanceof Type.WildcardType) {
            map.put(((Type.WildcardType)formal).tsym, targetType);
            return;
        }
        if (formal instanceof Type.ArrayType && targetType instanceof Type.ArrayType) {
            // The type arguments of an array type are those of its element type, which may differ in number (#1481)
            accumulateTypeInstantiations(types.elemtype(formal), types.elemtype(targetType), map);
            return;
        }
        if (targetType.tsym.isSubClass(formal.tsym, types)) {
            // The type arguments of the target as a 'formal', which may differ from its own (#1379)
            Type base = formal instanceof Type.ClassType ? types.asSuper(targetType, formal.tsym) : targetType;
            if (base == null) base = targetType;
            if (formal.isParameterized() && base.allparams().isEmpty()) {
                // A raw type: its type arguments are unknown
                for (Type f: formal.allparams()) if (f instanceof TypeVar) map.put(f.tsym, types.erasure(f));
            } else {
                accumulateTypeInstantiations(formal.allparams(), base.allparams(), map);
            }
        }
        // FIXME - iterate to deepser levels as well.
    }

    public void accumulateTypeInstantiations(List<Type> formals, List<Type> targetTypes, Map<Symbol.TypeSymbol,Type> map) {
        while (formals.head != null && targetTypes.head != null) {
            accumulateTypeInstantiations(formals.head, targetTypes.head, map);
            formals = formals.tail;
            targetTypes = targetTypes.tail;
        }
        if (formals.head != null || targetTypes.head != null) {
            log.error("jml.internal","Mismatch in number of arguments in accumulateTypeInstantiations");
        }
    }
    
    // FIXME _ use a type visitor
    
    public Type mapTypeVars(Type t, Map<Symbol.TypeSymbol,Type> map) {
        if (t instanceof TypeVar) {
            Type r = map.get(t.tsym);
            if (r == null) r = t;
            return r;
        } else {
            List<Type> args = t.allparams();
            List<Type> newargs = mapTypeVars(args, map);
            if (newargs == args) return t;
            return new Type.ClassType(Type.noType, newargs, t.tsym);
        }
    }
    
    public List<Type> mapTypeVars(List<Type> tlist, Map<Symbol.TypeSymbol,Type> map) {
        ListBuffer<Type> buf = new ListBuffer<>();
        boolean changed = false;
        for (Type t: tlist) {
            Type tt = mapTypeVars(t,map);
            buf.add(tt);
            changed = changed || t != tt;
        }
        if (changed) return buf.toList();
        buf.clear();
        return tlist;
    }

    // FIXME - avoid this call -- no ModifierKind stored
    private JmlAnnotation tokenToAnnotationAST(String annName, int position, int endpos, JmlParser parser) {
        JCExpression t = utils.nametree(position,endpos,annName,parser);
        JmlAnnotation ann = factory.at(position).Annotation(t, List.<JCExpression> nil());
    	ann.sourcefile = Log.instance(context).currentSourceFile();

        if (parser != null) parser.storeEnd(ann, endpos);
        return ann;
    }

    public void addAnnotation(JCModifiers mods, int pos, int endPos, ModifierKind mk, JmlParser parser) {
 	   JmlAnnotation a = tokenToAnnotationAST(mk.fullAnnotation, pos, endPos, parser);
 	   if (a != null) {
 	 	   a.kind = mk;
 		   mods.annotations = mods.annotations.append(a);
 	   }
    }

    public JmlAnnotation addAnnotation(JCModifiers mods, JmlToken token, JmlParser parser) {
        JmlAnnotation a = makeAnnotation(token, parser);
        if (a != null) mods.annotations = mods.annotations.append(a);
        return a;
     }

    public JmlAnnotation makeAnnotation(JmlToken token, JmlParser parser) {
        JmlAnnotation a = tokenToAnnotationAST(((ModifierKind)token.jmlclausekind).fullAnnotation, token.pos, token.endPos, parser);
        if (a != null) {
            a.kind = (ModifierKind)token.jmlclausekind;
            a.token = token;
        }
        return a;
     }

    public JmlAnnotation makeAnnotation(int pos, ModifierKind kind) {
        JmlAnnotation a = tokenToAnnotationAST(kind.fullAnnotation, pos, pos, null);
        return a;
     }

    public JCExpression makeLocsetUnion(DiagnosticPosition pos, List<JCExpression> locsetExprs) {
        return makeJmlMethodInvocation(pos, LocsetExtensions.unionKind, JmlPrimitiveTypes.locsetTypeKind.getType(context), locsetExprs);
    }
    
    /** Makes the store-ref for the locations that are in all of locsetExprs */
    public JmlStoreRef makeLocsetIntersection(DiagnosticPosition pos, List<JCExpression> locsetExprs) {
        var locsetType = JmlPrimitiveTypes.locsetTypeKind.getType(context);
        JCExpression e = makeJmlMethodInvocation(pos, LocsetExtensions.intersectionKind, locsetType, locsetExprs);
        var r = factory.at(e.pos).JmlStoreRef(false, null, e, null, null, null, null);
        r.type = locsetType;
        return r;
    }
    
    public JCExpression makeLocset(JCExpression e) {
    	return makeJmlMethodInvocation(e, JmlPrimitiveTypes.locsetTypeKind, JmlPrimitiveTypes.locsetTypeKind.getType(context), e);
    }
    
    public JmlStoreRef makeLocsetEverything(DiagnosticPosition pos){
        JCExpression e = factory.at(pos).JmlSingleton(JmlPrimitiveTypes.everythingKind);
        var r = factory.at(e.pos).JmlStoreRef(true, null, null, null, null, null, e);
        r.type = JmlPrimitiveTypes.locsetTypeKind.getType(context);
        return r;
    }
    
    public JmlStoreRef makeLocsetNothing(DiagnosticPosition pos){
        JCExpression e = makeLocsetUnion(pos, List.<JCExpression>nil());
        var r = factory.at(e.pos).JmlStoreRef(false, null, e, null, null, null, null);
        r.type = JmlPrimitiveTypes.locsetTypeKind.getType(context);
        return r;
    }
    
     
     public boolean hasWildOrRange(JCExpression e) {
    	 if (e instanceof JCFieldAccess fa) {
    		 if (fa.name == null) return true;
    		 else return hasWildOrRange(fa.selected);
    	 } else if (e instanceof JCArrayAccess aa) {
    		 if (aa.index instanceof JmlRange r && (r.lo != r.hi || r.lo == null)) return true;
    		 return hasWildOrRange(aa.indexed);
    	 } else {
    		 return false;
    	 }
     }
     
     public JCExpression makeSubset(DiagnosticPosition pos, JCExpression small, JCExpression big) {
    	 return makeJmlMethodInvocation(pos, LocsetExtensions.subsetKind, syms.booleanType, small, big);
     }
     
     /* Makes an unattributed JmlStoreRef value from a store-ref-expression -- no expansion */
     public JmlStoreRef makeLocsetLiteral(JCExpression e) {
         JmlStoreRef sr = null;
//         if (e instanceof JCIdent id) {
//             sr = factory.at(e.pos).JmlStoreRef(false, null, null, null, null, null, e);
//             sr.id = id;
//         } else if (e instanceof JCArrayAccess aa) {
//             // An array store-ref, perhaps with a range
//             JmlRange r;
//             if (aa.index == null) {
//                 r = factory.at(aa.index).JmlRange(
//                         makeZeroEquivalentLit(aa.pos, JmlTypes.instance(context).BIGINT),
//                         makeLengthM1(e.pos(), aa.indexed));
//             } else if (!(aa.index instanceof JmlRange rr)) {
//                 r = factory.at(aa.index).JmlRange(aa.index, aa.index);
//             } else {
//                 r = factory.at(aa.index)
//                         .JmlRange(
//                                 rr.lo != null ? rr.lo
//                                         : makeZeroEquivalentLit(rr.pos,
//                                                 JmlTypes.instance(context).BIGINT),
//                                 rr.hi != null ? rr.hi : makeLengthM1(e.pos(), aa.indexed));
//             }
//             sr = factory.at(e.pos).JmlStoreRef(false, null, null, aa.indexed, r, null, e);
//         } else if (e instanceof JCFieldAccess fa) {
//             sr = factory.at(e.pos).JmlStoreRef(false, null, null, fa.selected, fa.name, null, e);
//         } else if (e instanceof JmlSingleton s) {
//             // \nothing or \everything
//             if (s.kind == JMLPrimitiveTypes.everythingKind) {
//                 sr = factory.at(e.pos).JmlStoreRef(true, null, null, null, null, null, e);
//             } else if (s.kind == JMLPrimitiveTypes.nothingKind) {
//                 sr = factory.at(e.pos).JmlStoreRef(false, null, null, null, null, null, e);
//             } else {
//                 // error should be already given
//                 if (utils.jmlverbose == Utils.JMLVERBOSE) log.error(s.pos, "jml.message", "Not a store-ref expression: " + e);
//             }
////         } else if (e instanceof JmlMethodInvocation mi && mi.kind == LocsetExtensions.unionKind) {
////             // A call of union -- we flatten the call
////             mi.args.stream().forEach(arg -> list.addAll(makeJmlStoreRef(pos, arg, baseClassSym, expand)));
//         } else {
//             // A locset expression
//             sr = factory.at(e.pos).JmlStoreRef(false, null, e, null, null, null, e);
//         }
         sr = factory.at(e.pos).JmlStoreRef(false, null, null, null, null, null, e);
         return sr;
     }
     
}
