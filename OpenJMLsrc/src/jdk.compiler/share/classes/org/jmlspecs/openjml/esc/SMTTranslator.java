/*
 * This file is part of the OpenJML project. 
 * Author: David R. Cok
 */
package org.jmlspecs.openjml.esc;

import java.util.*;
import java.util.stream.Collectors;

import static org.jmlspecs.openjml.ext.StatementExprExtensions.*;
import static org.jmlspecs.openjml.ext.FunctionLikeExpressions.*;
import static org.jmlspecs.openjml.ext.MiscExpressions.*;
import static org.jmlspecs.openjml.ext.StateExpressions.*;
import static org.jmlspecs.openjml.ext.Operators.*;

import org.jmlspecs.openjml.*;
import org.jmlspecs.openjml.JmlTree.*;
import org.jmlspecs.openjml.ext.JmlPrimitiveTypes;
import org.jmlspecs.openjml.ext.QuantifiedExpressions;
import org.jmlspecs.openjml.visitors.JmlTreeScanner;
import org.smtlib.ICommand;
import org.smtlib.ICommand.IScript;
import org.smtlib.IExpr;
import org.smtlib.IExpr.*;
import org.smtlib.ISort;
import org.smtlib.SMT;
import org.smtlib.SMT.Configuration;
import org.smtlib.command.*;
import org.smtlib.impl.Factory;
import org.smtlib.impl.SMTExpr.Numeral;
import org.smtlib.impl.Script;

import com.sun.tools.javac.code.*;
import com.sun.tools.javac.code.Type.*;
import com.sun.tools.javac.model.JavacTypes;
import com.sun.tools.javac.tree.*;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.JCDiagnostic.DiagnosticPosition;
import com.sun.tools.javac.util.Log;
import com.sun.tools.javac.util.Name;
import com.sun.tools.javac.util.Names;

/** This class translates a BasicBlock program into SMTLIB;
 *  a new instance of the class is needed for each BasicBlock program translated.
 *  <P>
 * The input program is a BasicBlock program, which may consist of the
 * following kinds of statements:
 * <UL>
 * <LI>declaration statements with or without initializers (TODO - what kinds of types)
 * <LI>JML assume statements
 * <LI>JML assert statements
 * <LI>JML comment statements
 * </UL>
 * Expressions may include the following:
 * <UL>
 * <LI>Java operators: + - * / % comparisons bit-operations logic-operators
 * <LI>field access - TODO?
 * <LI>array access - TODO?
 * <LI>STORE and SELECT functions using Java method class (JCMethodInvocation)
 * <LI>method calls (TODO - any restrictions?)
 * </UL>
 */
public class SMTTranslator extends JmlTreeScanner {

    /** The compilation context */
    protected Context context;
    
    /** The error log */
    final protected Log log;
    
    /** The symbol table for this compilation context */
    final protected Symtab syms;
    
    /** The Names table for this compilation context */
    final protected Names names;
    
    /** Cached value of the types tool */
    final protected javax.lang.model.util.Types types;
    
    final protected JmlTypes jmltypes;
    
    /** Cached instance of the JmlTreeUtils tool for the context. */
    final protected JmlTreeUtils treeutils;
    
    /** Cached instance of the org.jmlspecs.openjml.Utils tool for the context. */
    final protected Utils utils;
    
    /** The factory for creating SMTLIB expressions */
    final protected Factory F;
    
    /** Commonly used SMTLIB expressions - using these shares structure */
    final protected ISort bv32Sort;
    final protected ISort bv64Sort;
    final protected ISort bv16Sort;
    final protected ISort bv8Sort;
    final protected ISort intSort;
    final protected ISort boolSort;
          protected ISort realSort;
    final protected ISort float32Sort;
    final protected ISort float64Sort;
    final protected ISort stringSort;
    final protected ISort intsetSort;
          protected ISort rangeSort;
    final protected IExpr.ISymbol distinctSym;
    final protected IExpr.ISymbol iteSym;
    final protected IExpr.ISymbol andSym;
    final protected IExpr.ISymbol orSym;
    final protected IExpr.ISymbol notSym;
    final protected IExpr.ISymbol negSym;
    final protected IExpr.ISymbol arraySym;
    final protected IExpr.ISymbol seqSym;
    final protected IExpr.ISymbol setSym;
    final protected IExpr.ISymbol mapSym;
    final protected IExpr.ISymbol stringSym;
    final protected IExpr.ISymbol ARRAYSym;
    final protected IExpr.ISymbol eqSym;
    final protected IExpr.ISymbol leSym;
    final protected IExpr.ISymbol impliesSym;
    final protected IExpr.ISymbol selectSym;
    final protected IExpr.INumeral zero;
    
    /** Commonly used SMT terms that model Java+JML - using these shares structure */
    final protected ISort refSort;
    final protected ISort javaTypeSort;
    final protected ISort jmlTypeSort;
    final protected IExpr.ISymbol thisSym;
    final protected IExpr.ISymbol nullSym;
    final protected IExpr.ISymbol nullStringSym;
    final protected IExpr.ISymbol MAKEJMLARRAYsym;

    final protected IExpr.ISymbol lengthSym;
    final protected IExpr.ISymbol stringLengthSym;
    
    public boolean useBV;
    /** --esc-bv=mixed (#1391): each integer value is an Int or a bit-vector according to its group (IntClassifier);
     *  useBV is then the representation of the expression being translated */
    protected boolean mixed;

    /** Under --esc-bv=mixed, whether some group is bit-vector */
    protected boolean mixedBV;
    protected IntClassifier classifier;
    /** Whether \string is the SMT-LIB String sort and its operations are the Strings theory's (#1043) */
    public boolean useStrings;
    /** Whether float and double are modeled with the SMT FloatingPoint theory (rather than as reals); cf. --fpreal */
    public boolean useFP;

    /** The model of float and double as reals with special values, when not using the FloatingPoint theory */
    protected /*@ nullable */ FpRealModel fpr;
    public boolean quantOK = true;

    // These are strings that are part of our modeling of Java+JML and are
    // more or less arbitrary. Strings like these that are used only once
    // may be simply used in place.
    // Strings that are defined by SMTLIB are used explicitly in place.
    public static final String NULL = "NULL";
    public static final String NULLSTRING = "NULLSTRING";
    public static final String this_ = makeBarEnclosedString(Strings.THIS); // Must be the same as the id used in JmlAssertionAdder
    public static final String REF = "REF"; // SMT sort for Java references
    public static final String JAVATYPESORT = REF; // "JavaTypeSort";
    public static final String JMLTYPESORT = "|`JMLTypeSort|";
    public static final String JAVASUBTYPEP = "|`javaSubTypePr|";
    public static final String JAVASUBTYPE = "|`javaSubTypeEq|";
    public static final String JMLSUBTYPEP = "|`jmlSubTypePr|";
    public static final String JMLSUBTYPE = "|`jmlSubTypeEq|";
    public static final String MAKEJMLARRAYTYPE = "|`makeJMLArrayType|";
    public static final String MAKEJAVAARRAYTYPE = "|`makeJavaArrayType|";
    public static final String arrayLength = "__JMLlength"; // array length -- this is the encoded name produced in BasicBlocker2
    public static final String arrays_ = BasicBlocker2.ARRAY_BASE_NAME; // Must match BasicBlocker2
    public static final String concat = "stringConcat";
    public static final String stringAt = "stringAt";
    public static final String stringOOB = "stringOOB";
    public static final String nonnullelements = "nonnullelements";
    public static final String arrayElemType = "__arrayElemType";
    public static final String isarray = "__isarray";
    public static final String stringlt = "|`stringlt|";
    public static final String stringle = "|`stringle|";
    public static final String stringgt = "|`stringgt|";
    public static final String stringge = "|`stringge|";
    public static final String numargs = "|`numargs|";

    /** A convenience declaration, to avoid calling the constructor for every empty list */
    public static final List<ISort> emptyList = new LinkedList<ISort>();
    
    public static final List<IDeclaration> emptyDeclList = new LinkedList<IDeclaration>();
    
    /** SMTLIB subexpressions - the result of each visit call */
    protected IExpr result;
    
    /** The SMTLIB script as it is being constructed */
    protected IScript script;
    
    /** Identification of the source material, such as the method being translated, for error messages */
    protected String source;
    
    /** The sequence of commands (after startCommands) */
    protected List<ICommand> commands;
    
    /** The list of initial commands */
    protected List<ICommand> startCommands;
    
    /** A collection of all newly defined sorts */
    final protected Map<Type,Integer> newSorts = new HashMap<>();
    
    /** A list that accumulates all the Java type constants used */
    final protected Set<Type> javaTypes = new HashSet<Type>();

    /** A list that accumulates all the Java type constants used */
    final protected Map<String,IExpr> javaParameterizedTypes = new HashMap<String,IExpr>();

    /** A list that accumulates all the Java type names as used in SMT */
    final protected Set<String> javaTypeSymbols = new HashSet<String>();
    
    final Symbol REAL;
    final Symbol BIGINT;
    final Symbol STRING;
    final Symbol TYPE;
    final Symbol RANGE;
    final Symbol SEQ;
    
    /** A counter used to make String literal identifiers unique */
    int stringCount = 0;

    /** A counter used to make double literal identifiers unique */
    int doubleCount = 0;

    /** A counter used to make identifiers unique */
    int uniqueCount = 0;
    
    private int assumeCount = -2;
    
    /** An internal field used to indicate whether we are translating expressions inside a quantified expression */
    boolean inQuant = false;

    /** The variables bound (by quantifiers, \\let and function definitions) around the expression
     * being translated, innermost last. A recursive function that translates \\sum, \\product or
     * \\num_of takes them as parameters, since its body may use them (see recursiveQuantifier). */
    protected final LinkedList<IDeclaration> bindingScope = new LinkedList<>();

    /** A counter that makes the names of the recursive functions for \\sum, \\product and \\num_of unique */
    protected int recursiveQuantifierCount = 0;

    /** The recursive functions defined in the current script, by their definition (see recursiveQuantifier) */
    protected final java.util.Map<String,ISymbol> recursiveFunctions = new java.util.HashMap<>();

    /** True when translating the body of a quantified expression that has no explicit triggers, so
     * that the solver must infer triggers from the body (see quantDivMod) */
    boolean inUntriggeredQuant = false;

    /** Names of the uninterpreted forms of Java integer / and %, used inside quantifier bodies (see quantDivMod) */
    static final String cdivq = "|#cdivq#|";
    static final String cmodq = "|#cmodq#|";

    /** Whether cdivq and cmodq have been declared in the current script */
    boolean cdivqDeclared = false;

    /** The SMT predicate for the lock order <# (#117) */
    public static final String LOCKLT = "_JML_lockLT";
    /** Whether LOCKLT has been declared in this script */
    boolean lockOrderDeclared = false;
    /** The SMT function for \max (#117) */
    public static final String LOCKMAX = "_JML_lockMax";
    /** Whether LOCKMAX has been declared in this script */
    boolean lockMaxDeclared = false;
    /** Whether the bit-pattern functions of Float32 (index 0) and Float64 (index 1) are declared in this script */
    boolean[] fpBitsDeclared = new boolean[2];
    /** The number of occurrences of the bit-pattern functions in this script (see fpBits) */
    int fpBitsCount = 0;

    /** Whether nanSign's function has been declared */
    boolean nanSignDeclared = false;

    /** The number of uses of nanSign's function */
    int nanSignCount = 0;
    boolean cmodqDeclared = false;

    /** Whether the rounding functions to Float32 (index 0) and Float64 (index 1) are declared in this script (see realToFP) */
    boolean[] fpRoundDeclared = new boolean[2];

    /** A float or double (type t) term 'value' and a real term 'real': 'real' is the value of 'value' if fromFP, and
     * otherwise 'value' is 'real' rounded */
    record GroundFP(TypeTag t, IExpr real, IExpr value, boolean fromFP) {}

    /** Float and double terms with known real values, linked to the rounding functions at the end of convert */
    List<GroundFP> groundFPs = new LinkedList<>();

    /** A Java integer / or % outside any quantifier: name is cdivq or cmodq, args its operands and
     * value its (direct) translation */
    record GroundDivMod(String name, List<IExpr> args, IExpr value) {}

    /** The / and % terms translated outside quantifiers, linked to cdivq and cmodq at the end of convert */
    List<GroundDivMod> groundDivMods = new LinkedList<>();

    /** Set when the translation contains nonlinear integer arithmetic: a multiplication of two
     * non-numerals, or a division or remainder whose divisor is not a numeral */
    public boolean nonlinear = false;

    /** A mapping from Java expressions to/from SMT expressions */
    final public BiMap<JCExpression,IExpr> bimap = new BiMap<JCExpression,IExpr>();

    /** The (printed) names of all variables bound in the translation -- quantifier, let and
     * define-fun parameters. An expression mentioning one of these has no value in a model, so
     * it must not be sent to the solver in a get-value command (cvc5 treats that as a fatal
     * parse error and stops responding). */
    final public java.util.Set<String> boundNames = new java.util.HashSet<>();

    
    /** The constructor - create a new instance for each Basic Program to be translated */
    public SMTTranslator(Context context, String source, Configuration smtConfig) {
        this.context = context;
        this.source = source;
        // OpenJDK tools
        log = Log.instance(context);
        syms = Symtab.instance(context);
        names = Names.instance(context);
        types = JavacTypes.instance(context);
        treeutils = JmlTreeUtils.instance(context);
        utils = org.jmlspecs.openjml.Utils.instance(context);
        jmltypes = JmlTypes.instance(context);
        
        // SMT factory and commonly used objects
        F = new org.smtlib.impl.Factory(smtConfig);
        boolSort = F.createSortExpression(F.symbol("Bool")); // From SMT
        intSort = F.createSortExpression(F.symbol("Int")); // From SMT
        {
            List<IIndex> bits = new LinkedList<IIndex>();
            bits.add(F.numeral(32));
            bv32Sort = F.createSortExpression(F.id(F.symbol("BitVec"), bits));
            bits = new LinkedList<IIndex>(); bits.add(F.numeral(64));
            bv64Sort = F.createSortExpression(F.id(F.symbol("BitVec"), bits));
            bits = new LinkedList<IIndex>(); bits.add(F.numeral(16));
            bv16Sort = F.createSortExpression(F.id(F.symbol("BitVec"), bits));
            bits = new LinkedList<IIndex>(); bits.add(F.numeral(8));
            bv8Sort = F.createSortExpression(F.id(F.symbol("BitVec"), bits));
        }
        float32Sort = F.createSortExpression(F.symbol("Float32")); // From SMT FloatingPoint theory
        float64Sort = F.createSortExpression(F.symbol("Float64"));
        arraySym = F.symbol("Array"); // From SMT Array theory
        seqSym = F.symbol("SEQ");
        setSym = F.symbol("SET");
        mapSym = F.symbol("MAP");
        stringSym = F.symbol("STRINGJML"); // STRING is a reserved word in SMT-LIB
        ARRAYSym = F.symbol("ARRAY"); // for the JML \array type
        stringSort = F.createSortExpression(stringSym);
        intsetSort = F.createSortExpression(arraySym, intSort, boolSort);
        eqSym = F.symbol("="); // Name determined by SMT Core theory
        leSym = F.symbol("<="); // Name determined by SMT Ints theory
        iteSym = F.symbol("ite"); // Name determined by SMT Core theory
        andSym = F.symbol("and"); // Name determined by SMT Core theory
        orSym = F.symbol("or"); // Name determined by SMT Core theory
        notSym = F.symbol("not"); // Name determined by SMT Core theory
        negSym = F.symbol("-"); // Name determined by SMT arithmetic theories
        distinctSym = F.symbol("distinct"); // Name determined by SMT Core theory
        impliesSym = F.symbol("=>"); // Name determined by SMT Core theory
        selectSym = F.symbol("select"); // Name determined by SMT Array Theory
        MAKEJMLARRAYsym = F.symbol(MAKEJMLARRAYTYPE);
        zero = F.numeral(0);
        
        // Names used in mapping Java/JML to SMT
        refSort = F.createSortExpression(F.symbol(REF));
        nullSym = F.symbol(NULL);
        nullStringSym = F.symbol(NULLSTRING);
        thisSym = F.symbol(this_);
        javaTypeSort = F.createSortExpression(F.symbol(JAVATYPESORT));
        jmlTypeSort = F.createSortExpression(F.symbol(JMLTYPESORT));
        lengthSym = F.symbol(arrayLength);
        stringLengthSym = F.symbol("stringLength");

        STRING = JmlPrimitiveTypes.stringTypeKind.getSymbol(context);
        BIGINT = JmlPrimitiveTypes.bigintTypeKind.getSymbol(context);
        REAL = JmlPrimitiveTypes.realTypeKind.getSymbol(context);
        TYPE = JmlPrimitiveTypes.TYPETypeKind.getSymbol(context);
        RANGE = JmlPrimitiveTypes.rangeTypeKind.getSymbol(context);
        SEQ = JmlPrimitiveTypes.seqTypeKind.getSymbol(context);

    }
    
    /** Adds symbols for the theory of Reals, if they are used */
    protected void addReal() {
        if (realSort == null) {
            realSort = F.createSortExpression(F.symbol("Real")); // From SMT
            List<ISort> args = Arrays.asList(refSort); // List of one element 
            ICommand c = new C_declare_fun(F.symbol("realValue"),args, realSort);
            commands.add(c);
        }
    }
    
    protected void addReals(SMT smt) {
        if (realSort != null) {
            List<IExpr> a = reals.values().stream().map(s->(IExpr)F.symbol(s)).collect(Collectors.toList());
            ICommand c = new C_assert(F.fcn(distinctSym, a));
            commands.add(c);
        }
    }
    
    final public static String rangeTypeName = "|`RANGE|";
    final public static String rangefcn = "|`range:of|";
    final public static String rangelo = "|`range:lo|";
    final public static String rangehi = "|`range:hi|";
    final public static String rangeex = "|`range:ex|";
    final public static String rangeeq = "|`range:eq|";
    
    protected void addRange(SMT smt) {
        addCommand(smt,"(declare-sort "+rangeTypeName+" 0)");
        addCommand(smt,"(declare-fun "+rangefcn+" (Int Int) "+rangeTypeName+")");
        addCommand(smt,"(declare-fun "+rangelo+" ("+rangeTypeName+") Int)");
        addCommand(smt,"(declare-fun "+rangehi+" ("+rangeTypeName+") Int)");
        addCommand(smt,"(declare-fun "+rangeex+" ("+rangeTypeName+") Bool)");
        addCommand(smt,"(define-fun "+rangeeq+" (( p "+rangeTypeName+") (q "+rangeTypeName+")) "+boolSort+" (or "
                + "(and (= ("+rangeex+" p) ("+rangeex+" q)) (= ("+rangelo+" p) ("+rangelo+" q)) (= ("+rangehi+" p) ("+rangehi+" q)))"
                + "(and ("+rangeex+" p) (not ("+rangeex+" q)) (= ("+rangelo+" p) ("+rangelo+" q)) (= ("+rangehi+" p) (+ 1 ("+rangehi+" q))))"
                + "(and (not ("+rangeex+" p)) ("+rangeex+" q) (= ("+rangelo+" p) ("+rangelo+" q)) (= (+ 1 ("+rangehi+" p)) ("+rangehi+" q)))"
                + "))");
        addCommand(smt,"(assert (forall ((i Int)(j Int)) (= i ("+rangelo+" ("+rangefcn+" i j))))) ");
        addCommand(smt,"(assert (forall ((i Int)(j Int)) (= j ("+rangehi+" ("+rangefcn+" i j))))) ");
        addCommand(smt,"(assert (forall ((i Int)(j Int)) (not ("+rangeex+" ("+rangefcn+" i j))))) ");
        recordFcn(rangefcn);
        recordFcn(rangelo);
        recordFcn(rangehi);
        recordFcn(rangeex);
        recordFcn(rangeeq);
        rangeSort = F.createSortExpression(F.symbol(rangeTypeName));
    }
    
    /** Adds all the definitions and axioms regarding the types used in the program */
    protected int addTypeModel(SMT smt) {
        List<ISort> args = Arrays.asList(refSort); // List of one element 
        ICommand c;
        // div truncates towards minus infinity, C & java / truncates towards 0
        // lhs / rhs ===  lhs >= 0 ? lhs div rhs : (-lhs) div (-rhs)
         // (declare-sort JavaTypeSort 0)
        if (JAVATYPESORT != REF) {
            c = new C_declare_sort(F.symbol(JAVATYPESORT),zero);
            commands.add(c);
        }
        c = new C_declare_sort(F.symbol("T_void"),zero);
        commands.add(c);
        
        String q = JmlOption.QUANTS_FOR_TYPES.value(context);
        boolean quants = false;
        if ("true".equals(q)) quants = true;
        else if ("false".equals(q)) quants = false;
        else {
            //boolean b = true; // JmlOption.isOption(context, JmlOption.MINIMIZE_QUANTIFICATIONS);
            quants = true; // FIXME - set true if there are any type variables
        }
        // (declare-sort JMLTypeSort 0)
        c = new C_declare_sort(F.symbol(JMLTYPESORT),zero);
        commands.add(c);
        // (declare-fun javaTypeOf (REF) JAVATYPESORT))
        c = new C_declare_fun(F.symbol("javaTypeOf"),args, javaTypeSort);
        commands.add(c);
        // (declare-fun jmlTypeOf (REF) JMLTYPESORT))
        c = new C_declare_fun(F.symbol("jmlTypeOf"),args, jmlTypeSort);
        commands.add(c);
        c = new C_declare_fun(F.symbol("typearg1"), Arrays.asList(new ISort[]{jmlTypeSort}), jmlTypeSort);
        commands.add(c);
        c = new C_declare_fun(F.symbol("typearg2"), Arrays.asList(new ISort[]{jmlTypeSort}), jmlTypeSort);
        commands.add(c);
        c = new C_declare_fun(F.symbol("typearg3"), Arrays.asList(new ISort[]{jmlTypeSort}), jmlTypeSort);
        commands.add(c);

        // (declare-fun JAVASUBTYPE (JAVATYPESORT JAVATYPESORT) Bool)
        c = new C_declare_fun(F.symbol(JAVASUBTYPE),
                Arrays.asList(new ISort[]{javaTypeSort,javaTypeSort}), 
                boolSort);
        commands.add(c);

        // (declare-fun JMLSUBTYPE (JMLTYPESORT JMLTYPESORT) Bool)
        c = new C_declare_fun(F.symbol(JMLSUBTYPE),
                Arrays.asList(new ISort[]{jmlTypeSort,jmlTypeSort}), 
                boolSort);
        commands.add(c);
        addCommand(smt,"(define-fun "+JMLSUBTYPEP+" (( p "+JMLTYPESORT+")(q "+JMLTYPESORT+")) "+boolSort+" (and ("+JMLSUBTYPE+" p q) (not (=  p q)) ))");
        addCommand(smt,"(define-fun "+JAVASUBTYPEP+" (( p "+JAVATYPESORT+")(q "+JAVATYPESORT+")) "+boolSort+" (and ("+JAVASUBTYPE+" p q) (not (=  p q)) ))");

        // (declare-fun erasure (JMLTYPESORT) JAVATYPESORT)
        c = new C_declare_fun(F.symbol("|`erasure|"),
                Arrays.asList(new ISort[]{jmlTypeSort}), 
                javaTypeSort);
        commands.add(c);
        c = new C_declare_fun(F.symbol("|`erasure_java|"),
                Arrays.asList(new ISort[]{javaTypeSort}), 
                javaTypeSort);
        commands.add(c);

        addCommand(smt,"(declare-fun _JMLT_0 ("+JAVATYPESORT+") "+JMLTYPESORT+")");
        addCommand(smt,"(declare-fun _JMLT_1 ("+JAVATYPESORT+" "+JMLTYPESORT+") "+JMLTYPESORT+")");
        addCommand(smt,"(declare-fun _JMLT_2 ("+JAVATYPESORT+" "+JMLTYPESORT+" "+JMLTYPESORT+") "+JMLTYPESORT+")");
        addCommand(smt,"(declare-fun _JMLT_3 ("+JAVATYPESORT+" "+JMLTYPESORT+" "+JMLTYPESORT+" "+JMLTYPESORT+") "+JMLTYPESORT+")");
        addCommand(smt,"(declare-fun |`numargs| ("+JMLTYPESORT+") "+intSort+")");

        if (quantOK) addCommand(smt,"(assert (forall ((o REF)) (= (|`erasure_java| (javaTypeOf o)) (javaTypeOf o))))");
        if (quantOK) addCommand(smt,"(assert (forall ((o REF)) (= (|`erasure| (jmlTypeOf o)) (javaTypeOf o))))");
        if (quantOK) addCommand(smt,"(assert (forall ((o "+JAVATYPESORT+")) (= (|`erasure| (_JMLT_0 o)) o)))");
        if (quantOK) addCommand(smt,"(assert (forall ((o "+JAVATYPESORT+")(a1 "+JMLTYPESORT+")) (= (|`erasure| (_JMLT_1 o a1)) o)))");
        if (quantOK) addCommand(smt,"(assert (forall ((o "+JAVATYPESORT+")(a1 "+JMLTYPESORT+")(a2 "+JMLTYPESORT+")) (= (|`erasure| (_JMLT_2 o a1 a2)) o)))");
        
        addCommand(smt,"(declare-fun "+MAKEJAVAARRAYTYPE+" ("+JAVATYPESORT+") "+JAVATYPESORT+")");
        addCommand(smt,"(declare-fun _isArrayType ("+JAVATYPESORT+") Bool)");
        addCommand(smt,"(declare-fun _isAbstractType ("+JAVATYPESORT+") Bool)");
        addCommand(smt,"(declare-fun "+MAKEJMLARRAYTYPE+" ("+JMLTYPESORT+") "+JMLTYPESORT+")");
        addCommand(smt,"(declare-fun _isJMLArrayType ("+JMLTYPESORT+") Bool)");
        addCommand(smt,"(declare-fun "+arrayElemType+" ("+JMLTYPESORT+") "+JMLTYPESORT+")");
        if (quantOK) {
        // Explicit :pattern triggers below: z3 >= 4.12 otherwise infers overly general triggers
        // (e.g. {(erasure T)}, {(_JMLT_0 T)}) that form matching loops and exhaust memory.
        addCommand(smt,"(assert (forall ((T "+JMLTYPESORT+")) (! (= (|`erasure| ("+MAKEJMLARRAYTYPE+" T)) ("+MAKEJAVAARRAYTYPE+" (|`erasure| T))) :pattern ((|`erasure| ("+MAKEJMLARRAYTYPE+" T))))))");
        addCommand(smt,"(assert (forall ((T1 "+JMLTYPESORT+")(T2 "+JMLTYPESORT+"))  (! (=> ("+JMLSUBTYPE+" T1 T2) ("+JAVASUBTYPE+" (|`erasure| T1) (|`erasure| T2))) :pattern (("+JMLSUBTYPE+" T1 T2)))))");
        addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(T3 "+JMLTYPESORT+"))  (! (= ("+JAVASUBTYPE+" T1 T2) ("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T3))) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T3))))))");
        addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(T3 "+JMLTYPESORT+")(T4 "+JMLTYPESORT+"))  (! (=> (and ("+JAVASUBTYPE+" T1 T2) (not (= T3 T4))) (not ("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T4)))) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T4))))))");
        addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(T3 "+JMLTYPESORT+")(T4 "+JMLTYPESORT+"))  (! (=> ("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T4))   (and ("+JAVASUBTYPE+" T1 T2) (= T3 T4)) ) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 T3) (_JMLT_1 T2 T4))))))");
        addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(T3 "+JMLTYPESORT+")(T4 "+JMLTYPESORT+"))  (=> (= (_JMLT_1 T1 T3) (_JMLT_1 T2 T4))   (and (= T1 T2) (= T3 T4)) ) )))");
        //addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")) (= ( "+arrayElemType+" ("+MAKEJAVAARRAYTYPE+" T)) T)))");
        }
        if (quants && quantOK) {
            addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")) (! (= (_JMLT_0 (" +MAKEJAVAARRAYTYPE+ " T)) ( "+MAKEJMLARRAYTYPE+" (_JMLT_0 T))  ) :pattern ((_JMLT_0 (" +MAKEJAVAARRAYTYPE+ " T)))) ))");
            addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")(T1 "+JMLTYPESORT+")) (! (= (_JMLT_1 (" +MAKEJAVAARRAYTYPE+ " T) T1) ( "+MAKEJMLARRAYTYPE+" (_JMLT_1 T T1))  ) :pattern ((_JMLT_1 (" +MAKEJAVAARRAYTYPE+ " T) T1))) ))");
            addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")(T1 "+JMLTYPESORT+")(T2 "+JMLTYPESORT+")) (! (= (_JMLT_2 (" +MAKEJAVAARRAYTYPE+ " T) T1 T2) ( "+MAKEJMLARRAYTYPE+" (_JMLT_2 T T1 T2))  ) :pattern ((_JMLT_2 (" +MAKEJAVAARRAYTYPE+ " T) T1 T2))) ))");
            addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")) (=> (_isJMLArrayType (_JMLT_0 T)) (_isArrayType T)) ))");
            addCommand(smt,"(assert (forall ((T "+JMLTYPESORT+")) (=> (_isArrayType (|`erasure| T)) (_isJMLArrayType T) ) ))");
            addCommand(smt,"(assert (forall ((T "+JMLTYPESORT+")) (= ( "+arrayElemType+" ("+MAKEJMLARRAYTYPE+" T)) T)))");
            addCommand(smt,"(assert (forall ((T "+JAVATYPESORT+")) (_isArrayType ("+MAKEJAVAARRAYTYPE+" T)) ))");
            addCommand(smt,"(assert (forall ((T "+JMLTYPESORT+")) (_isJMLArrayType ("+MAKEJMLARRAYTYPE+" T)) ))");
            // No object's dynamic type is an abstract class or an interface (#1259)
            addCommand(smt,"(assert (forall ((o REF)) (! (=> (distinct o NULL) (not (_isAbstractType (javaTypeOf o)))) :pattern ((javaTypeOf o)))))");
            // A subtype of an array type is an array type (#743)
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")) (! (=> (and ("+JAVASUBTYPE+" T1 T2) (_isArrayType T2)) (_isArrayType T1)) :pattern (("+JAVASUBTYPE+" T1 T2)))))");
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+"))  (! (= ("+JAVASUBTYPE+" ("+MAKEJAVAARRAYTYPE+" T1)("+MAKEJAVAARRAYTYPE+" T2)) ("+JAVASUBTYPE+" T1 T2)) :pattern (("+JAVASUBTYPE+" ("+MAKEJAVAARRAYTYPE+" T1) ("+MAKEJAVAARRAYTYPE+" T2))))))");
            addCommand(smt,"(assert (forall ((T1 "+JMLTYPESORT+")(T2 "+JMLTYPESORT+"))  (! (= ("+JMLSUBTYPE+" ("+MAKEJMLARRAYTYPE+" T1)("+MAKEJMLARRAYTYPE+" T2)) ("+JMLSUBTYPE+" T1 T2)) :pattern (("+JMLSUBTYPE+" ("+MAKEJMLARRAYTYPE+" T1) ("+MAKEJMLARRAYTYPE+" T2))))))");
        }
        
        addCommand(smt, "(define-fun |`arrayREF| ((id (Array REF (Array Int REF)))(arr REF)(i Int)) REF (select (select id arr) i))");
        addCommand(smt, "(define-fun |`arrayInt| ((id (Array REF (Array Int Int)))(arr REF)(i Int)) Int (select (select id arr) i))");

        // The declaration + assertion form is nominally equivalent to the define_fcn form, but works better
        // for SMT solvers with modest (or no) support for quantifiers (like yices2).
        // Also, for Z3 4.3 at least, the declaration+assertion form results in many fewer timeouts.
        
        if (false) {
            // (define_fcn nonnullelements ((a REF)(arrays (Array REF (Array Int REF)))) 
            //                             Bool
            //                             (forall ((i Int)) (=> (and (<= 0 i) (< i (length a))) (distinct NULL (select (select arrays a) i)))))
            c = new C_define_fun(F.symbol(nonnullelements),
                    Arrays.asList(new IDeclaration[]{F.declaration(F.symbol("a"),refSort),
                            F.declaration(F.symbol("arrays"),
                                    F.createSortExpression(arraySym,
                                            refSort,
                                            F.createSortExpression(arraySym,intSort,refSort)))}), 
                    boolSort,
                    F.forall(Arrays.asList(new IDeclaration[]{F.declaration(F.symbol("i"),intSort)}),
                            F.fcn(impliesSym,
                                    F.fcn(andSym,
                                            F.fcn(F.symbol("<="),F.numeral("0"),F.symbol("i")),
                                            F.fcn(F.symbol("<"), F.symbol("i"), F.fcn(selectSym,lengthSym,F.symbol("a")))
                                            ),
                                    F.fcn(distinctSym,
                                            nullSym,
                                            F.fcn(selectSym,
                                                    F.fcn(selectSym,F.symbol("arrays"),F.symbol("a")),
                                                    F.symbol("i"))))));
            commands.add(c);
        } else {
            // (declare_fcn nonnullelements ((a REF)(arrays (Array REF (Array Int REF)))) Bool)
            // (assert (forall ((a REF)(arrays (Array REF (Array Int REF)))) (= (nonnullelements a arrays)
            //                             (forall ((i Int)) (=> (and (<= 0 i) (< i (length a))) (distinct NULL (select (select arrays a) i)))))

            
            c = new C_declare_fun(F.symbol(nonnullelements),
                    Arrays.asList(new ISort[]{refSort,
                            F.createSortExpression(arraySym,
                                    refSort,
                                    F.createSortExpression(arraySym, useBV ? bv32Sort : intSort, refSort))}), 
                    boolSort);
            commands.add(c);
            c = new C_assert(
                    F.forall(Arrays.asList(F.declaration(F.symbol("a"),refSort),
                                           F.declaration(F.symbol("arrays"),
                                                   F.createSortExpression(arraySym,
                                                           refSort,
                                                           F.createSortExpression(arraySym,useBV ? bv32Sort : intSort,refSort)))
                                           ),
                            F.fcn(eqSym,
                                    F.fcn(F.symbol(nonnullelements), F.symbol("a"), F.symbol("arrays")),
                                    F.forall(Arrays.asList(F.declaration(F.symbol("i"),useBV ? bv32Sort : intSort)),
                                            F.fcn(impliesSym,
                                                    F.fcn(andSym,
                                                            F.fcn(useBV ? F.symbol("bvsle"): F.symbol("<="),useBV ? F.hex("00000000") : F.numeral("0"),F.symbol("i")),
                                                            F.fcn(useBV ? F.symbol("bvslt"): F.symbol("<"), F.symbol("i"), F.fcn(selectSym,lengthSym,F.symbol("a")))
                                                            ),
                                                    F.fcn(distinctSym,
                                                            F.symbol(NULL),
                                                            F.fcn(selectSym,F.fcn(selectSym,F.symbol("arrays"),F.symbol("a")),F.symbol("i"))
                                                            )
                                                    )
                                             )
                                    )));
            commands.add(c);
            

        }

        if (quants && quantOK) {
            // (forall ((t JMLTYPESORT) (tt JMLTYPESORT)) (==> (jmlSubtype t tt) (javaSubtype (|`erasure| t) (|`erasure| tt)))) 
            c = new C_assert(
                    F.forall(Arrays.asList(F.declaration(F.symbol("t"),jmlTypeSort),
                                           F.declaration(F.symbol("tt"),jmlTypeSort)
                                           ),
                            F.fcn(impliesSym,
                                    F.fcn(F.symbol(JMLSUBTYPE), F.symbol("t"), F.symbol("tt")),
                                    F.fcn(F.symbol(JAVASUBTYPE), F.fcn(F.symbol("|`erasure|"), F.symbol("t")), F.fcn(F.symbol("|`erasure|"), F.symbol("tt")))
                                    ),
                            Arrays.asList(F.fcn(F.symbol(JMLSUBTYPE), F.symbol("t"), F.symbol("tt"))))); // explicit trigger: z3 >= 4.12 otherwise infers {erasure t, erasure tt}
            commands.add(c);
//            // (forall ((r REF)) (= (|`erasure| (jmlTypeOf r)) (javaTypeof r)))
//            c = new C_assert(
//                    F.forall(Arrays.asList(F.declaration(F.symbol("r"),refSort)),
//                            F.fcn(eqSym,
//                                    F.fcn(F.symbol("|`erasure|"), F.fcn(F.symbol("jmlTypeOf"), F.symbol("r"))),
//                                    F.fcn(F.symbol("javaTypeOf"), F.symbol("r"))
//                                    )));
//            commands.add(c);
            
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")) (= (|`numargs| (_JMLT_0 JVT)) 0)))");

            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JVT2 "+JAVATYPESORT+")(JMLT "+JMLTYPESORT+")) (distinct (_JMLT_0 JVT) (_JMLT_1 JVT2 JMLT))))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JVT2 "+JAVATYPESORT+")(JMLT "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (distinct (_JMLT_0 JVT) (_JMLT_2 JVT2 JMLT JMLT2))))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JVT2 "+JAVATYPESORT+")(JMLT "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (distinct (_JMLT_1 JVT JMLT3) (_JMLT_2 JVT2 JMLT JMLT2))))");

            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JVT2 "+JAVATYPESORT+")(JMLT "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (= (= (_JMLT_1 JVT JMLT) (_JMLT_1 JVT2 JMLT2)) (and (= JVT JVT2) (= JMLT JMLT2)))))");

            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")) (= (|`erasure| (_JMLT_1 JVT JMLT1)) JVT)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")) (= (typearg1 (_JMLT_1 JVT JMLT1)) JMLT1)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")) (= (|`numargs| (_JMLT_1 JVT JMLT1)) 1)))");
            
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (=> (= (_JMLT_1 JVT JMLT1)(_JMLT_1 JVT JMLT2)) (= JMLT1 JMLT2))))");

            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (= (|`erasure| (_JMLT_2 JVT JMLT1 JMLT2)) JVT)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (= (typearg1 (_JMLT_2 JVT JMLT1 JMLT2)) JMLT1)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (= (typearg2 (_JMLT_2 JVT JMLT1 JMLT2)) JMLT2)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")) (= (|`numargs| (_JMLT_2 JVT JMLT1 JMLT2)) 2)))");
            
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (= (|`erasure| (_JMLT_3 JVT JMLT1 JMLT2 JMLT3)) JVT)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (= (typearg1 (_JMLT_3 JVT JMLT1 JMLT2 JMLT3)) JMLT1)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (= (typearg2 (_JMLT_3 JVT JMLT1 JMLT2 JMLT3)) JMLT2)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (= (typearg3 (_JMLT_3 JVT JMLT1 JMLT2 JMLT3)) JMLT3)))");
            addCommand(smt,"(assert (forall ((JVT "+JAVATYPESORT+")(JMLT1 "+JMLTYPESORT+")(JMLT2 "+JMLTYPESORT+")(JMLT3 "+JMLTYPESORT+")) (= (|`numargs| (_JMLT_3 JVT JMLT1 JMLT2 JMLT3)) 3)))");
            
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(J1 "+JMLTYPESORT+")(J2 "+JMLTYPESORT+")) (=> (= (_JMLT_1 T1 J1)(_JMLT_1 T2 J2)) (and (= T1 T2) (= J1 J2)))))");
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(J1 "+JMLTYPESORT+")) (! (=> ("+JAVASUBTYPE+" T1 T2) ("+JMLSUBTYPE+" (_JMLT_1 T1 J1) (_JMLT_1 T2 J1) )) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 J1) (_JMLT_1 T2 J1))))))"); // FIXME - this is true for collections, but necessarily always true?
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")(J1 "+JMLTYPESORT+")(J2 "+JMLTYPESORT+")) (! (=> (and ("+JAVASUBTYPE+" T1 T2) (distinct J1 J2)) (not ("+JMLSUBTYPE+" (_JMLT_1 T1 J1) (_JMLT_1 T2 J2) )) ) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 J1) (_JMLT_1 T2 J2))))))"); // FIXME - this is true for collections, but necessarily always true?
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(J1 "+JMLTYPESORT+")(J2 "+JMLTYPESORT+")) (! (= ("+JMLSUBTYPE+" (_JMLT_1 T1 J1)(_JMLT_1 T1 J2)) (= J1 J2)) :pattern (("+JMLSUBTYPE+" (_JMLT_1 T1 J1) (_JMLT_1 T1 J2))))))");
            
            addCommand(smt,"(assert (forall ((T1 "+JAVATYPESORT+")(T2 "+JAVATYPESORT+")) (=> (= T1 T2) ("+JAVASUBTYPE+" T1 T2))))");
            addCommand(smt,"(assert (forall ((T1 "+JMLTYPESORT+")(T2 "+JMLTYPESORT+")) (=> (= T1 T2) ("+JMLSUBTYPE+" T1 T2))))");

            addCommand(smt,"(assert (forall ((T1 "+JMLTYPESORT+")(T2 "+JMLTYPESORT+")) (! (=> ("+JMLSUBTYPE+" T1 T2) ("+JAVASUBTYPE+" (|`erasure| T1) (|`erasure| T2))) :pattern (("+JMLSUBTYPE+" T1 T2)))))");
        }
        
        // Record the location in the commands list at which all the type
        // definitions will be inserted
        return commands.size();
    }
    
    protected void addTypeRelationships(int loc, SMT smt) {
        // Insert type relationships, now that we have accumulated them all
        // Each type has a representation as a Java (erased type) and a JML type
        int len = javaTypes.size();
        List<ICommand> tcommands = new ArrayList<ICommand>(len*len*2 + 3*len);
        List<IExpr> typesymbols = new ArrayList<IExpr>(len);
        List<IExpr> jmltypesymbols = new ArrayList<IExpr>(len);
        List<ICommand> saved = commands;
        commands = tcommands;
        // Name order, so the solver input does not depend on the (identity) hash order of javaTypes
        List<Type> ordered = new ArrayList<>(javaTypes);
        ordered.sort(Comparator.comparing(SMTTranslator::typeKey));
        List<Type> sorts = new ArrayList<>(newSorts.keySet());
        sorts.sort(Comparator.comparing(t -> sortId(t).toString()));

        for (Type t: sorts) {
            Integer n = newSorts.get(t);
            tcommands.add(new C_declare_sort(
                    sortId(t),
                    F.numeral(n)));
        }
        for (Type ti: ordered) {
        	
            if (ti.getTag() == TypeTag.TYPEVAR) {
                if (ti instanceof Type.CapturedType) continue; 
                tcommands.add(new C_declare_fun(
                        (ISymbol)jmlTypeSymbol(ti),
                        emptyList,
                        jmlTypeSort));
            }

            if (jmltypes.isJmlType(ti) && !ti.toString().startsWith("org.jmlspecs.lang.")) {
                tcommands.add(new C_declare_sort(
                        (ISymbol)javaTypeSymbol(ti),
                        F.numeral(ti.tsym.type.getTypeArguments().size())));
            }
        }
        for (Type ti: ordered) {
            if (ti.getTag() == TypeTag.WILDCARD) continue;  // Did these already, so they are done before they are used
            if (ti.getTag() == TypeTag.TYPEVAR) continue; // Did these already, so they are done before they are used
            if (jmltypes.isJmlType(ti)) continue;
            // (declare-fun tjava () JavaTypeSort)
            // (declare-fun tjml () JMLTypeSort)
            // (assert (= (|`erasure| tjml) tjava))
            ISymbol tisym = (ISymbol)javaTypeSymbol(ti);
            tcommands.add(new C_declare_fun(
                    tisym,
                    emptyList,
                    javaTypeSort));
            typesymbols.add(tisym);
            if (!ti.tsym.type.isParameterized()) {
                // Note: ti.isParameterized() is true if the type name has actual parameters
                // ti.tsym.type.isParameterized() is true if the declaration has parameters
                // e.g.  java.util.Set is false on the first, but true on the second
                ISymbol tjsym = (ISymbol)jmlTypeSymbol(ti);
                tcommands.add(new C_declare_fun(
                        tjsym,
                        emptyList,
                        jmlTypeSort));
                jmltypesymbols.add(tjsym);
            }
        }
        for (Type ti: ordered) {
            if (ti.getTag() == TypeTag.WILDCARD) continue;  // Did these already, so they are done before they are used
            if (ti.getTag() == TypeTag.TYPEVAR) continue; // Did these already, so they are done before they are used
            if (jmltypes.isJmlType(ti)) continue;
            // (declare-fun tjava () JavaTypeSort)
            // (declare-fun tjml () JMLTypeSort)
            // (assert (= (|`erasure| tjml) tjava))
            ISymbol tisym = (ISymbol)javaTypeSymbol(ti);
            tcommands.add(new C_assert(F.fcn(notSym,F.fcn(F.symbol("_isArrayType"), javaTypeSymbol(ti))) ));
            // Arrays are subtypes only of Object, Cloneable and Serializable, so subtypes of other types are not arrays (#743)
            if (quantOK && ti.tsym != syms.objectType.tsym && ti.tsym != syms.cloneableType.tsym
                    && ti.tsym != syms.serializableType.tsym) {
                addCommand(smt,"(assert (forall ((t "+JAVATYPESORT+")) (! (=> ("+JAVASUBTYPE+" t "+tisym.toString()+") (not (_isArrayType t))) :pattern (("+JAVASUBTYPE+" t "+tisym.toString()+")))))");
            }
            if ((ti.tsym.flags() & Flags.FINAL) != 0) {
            	if (quantOK) addCommand(smt,"(assert (forall ((t "+JAVATYPESORT+")) (=> ("+JAVASUBTYPE+" t "+tisym.toString()+")  (= t "+tisym.toString()+"))))");
            }
            if ((ti.tsym.flags() & (Flags.ABSTRACT | Flags.INTERFACE)) != 0) {
                tcommands.add(new C_assert(F.fcn(F.symbol("_isAbstractType"), tisym)));
            }
            List<Type> permitted = quantOK ? permittedTypes(ti) : null;
            if (permitted != null) {
                // A subtype of a sealed type is the type itself or a subtype of a permitted direct subtype (#1259)
                StringBuilder sb = new StringBuilder();
                sb.append("(assert (forall ((t "+JAVATYPESORT+")) (! (=> ("+JAVASUBTYPE+" t "+tisym+") (or (= t "+tisym+")");
                for (Type p: permitted) sb.append(" ("+JAVASUBTYPE+" t "+javaTypeSymbol(p)+")");
                sb.append(")) :pattern (("+JAVASUBTYPE+" t "+tisym+")))))");
                addCommand(smt, sb.toString());
                if (!ti.tsym.type.isParameterized() && permitted.stream().noneMatch(p -> p.tsym.type.isParameterized())) {
                    IExpr tjsym = jmlTypeSymbol(ti);
                    sb = new StringBuilder();
                    sb.append("(assert (forall ((t "+JMLTYPESORT+")) (! (=> ("+JMLSUBTYPE+" t "+tjsym+") (or (= t "+tjsym+")");
                    for (Type p: permitted) sb.append(" ("+JMLSUBTYPE+" t "+jmlTypeSymbol(p)+")");
                    sb.append(")) :pattern (("+JMLSUBTYPE+" t "+tjsym+")))))");
                    addCommand(smt, sb.toString());
                }
            }
            if (!ti.tsym.type.isParameterized()) {
                // Note: ti.isParameterized() is true if the type name has actual parameters
                // ti.tsym.type.isParameterized() is true if the declaration has parameters
                // e.g.  java.util.Set is false on the first, but true on the second
            	ISymbol tjsym = (ISymbol)jmlTypeSymbol(ti);
                tcommands.add(new C_assert(F.fcn(notSym,F.fcn(F.symbol("_isJMLArrayType"), tjsym)) ));
                tcommands.add(new C_assert(F.fcn(
                        eqSym, 
                        F.fcn(F.symbol("_JMLT_0"),tisym),
                        tjsym)));
                tcommands.add(new C_assert(F.fcn(
                        eqSym, 
                        F.fcn(F.symbol("|`erasure|"),tjsym),
                        tisym)));
                if ((ti.tsym.flags() & Flags.FINAL) != 0) {
                    if (quantOK) addCommand(smt,"(assert (forall ((t "+JMLTYPESORT+")) (=> ("+JMLSUBTYPE+" t "+tjsym.toString()+")  (= t "+tjsym.toString()+"))))");
                } 
            } else {
                // currently we add the symbols even if the type is parameterized,
                // because it's not clear what to do differently with parameterized types;
                // the code below is copied directly from the if branch
                IExpr tjsym = jmlTypeSymbol(ti);
                if (tjsym instanceof ISymbol) {
                    tcommands.add(new C_declare_fun(
                            (ISymbol)tjsym,
                            emptyList,
                            jmlTypeSort));
                }
                tcommands.add(new C_assert(F.fcn(notSym,F.fcn(F.symbol("_isJMLArrayType"), tjsym)) ));
                tcommands.add(new C_assert(F.fcn(
                        eqSym, 
                        F.fcn(F.symbol("|`erasure|"),tjsym),
                        tisym)));
                if ((ti.tsym.flags() & Flags.FINAL) != 0 && quantOK) {
//                	if (ti.tsym.name == names.fromString("java.lang.Boolean"))
//                		{} // addCommand(smt,"(assert (forall ((t "+JMLTYPESORT+")) (=> ("+JMLSUBTYPE+" t "+tjsym.toString()+")  (= t "+tjsym.toString()+"))))");
//                	else if (ti.tsym.name == names.fromString("java.lang.Character"))
//            		{}
////                	else if (ti.tsym.name == names.fromString("java.lang.Integer"))
////            		{}
//                	else 
                		addCommand(smt,"(assert (forall ((t "+JMLTYPESORT+")) (=> ("+JMLSUBTYPE+" t "+tjsym.toString()+")  (= t "+tjsym.toString()+"))))");
                } 
            }
        }

        tcommands.add(new C_assert(F.fcn(F.symbol("distinct"),typesymbols)));
        tcommands.add(new C_assert(F.fcn(F.symbol("distinct"),jmltypesymbols)));
        
        for (Type ti: ordered) {
            if (jmltypes.isJmlType(ti)) continue;
            if (ti instanceof ArrayType) tcommands.add(new C_assert(F.fcn(
                    F.symbol(JAVASUBTYPE), javaTypeSymbol(ti), F.symbol("T_java_lang_Object"))));
        }
        int counti = 0;
        for (Type ti: ordered) {
            if (ti.getTag() == TypeTag.TYPEVAR) continue; 
            if (ti.getTag() == TypeTag.WILDCARD) continue; 
            if (jmltypes.isJmlType(ti)) continue;
            counti++;
            int countj = 0;
            for (Type tj: ordered) {
                if (tj.getTag() == TypeTag.TYPEVAR) continue; 
                if (tj.getTag() == TypeTag.WILDCARD) continue; 
                if (jmltypes.isJmlType(tj)) continue;
                countj++;
                // (assert (javaSubType t1 t2)) - or assert the negation
                // (assert (jmlSubType t1jml t2jml)) - or assert the negation
                
                boolean b;
                if (ti.isPrimitive() && tj.isPrimitive()) b = types.isSameType(ti, tj);
                else b = types.isSubtype(types.erasure(ti),types.erasure(tj));
                
                IExpr comp = F.fcn(F.symbol(JAVASUBTYPE), javaTypeSymbol(ti), javaTypeSymbol(tj));
                if (!b) comp = F.fcn(notSym,comp);
                tcommands.add(new C_assert(comp));
                comp = F.fcn(F.symbol(JAVASUBTYPE), F.fcn(F.symbol(MAKEJAVAARRAYTYPE),javaTypeSymbol(ti)), F.fcn(F.symbol(MAKEJAVAARRAYTYPE),javaTypeSymbol(tj)));
                if (!b) comp = F.fcn(notSym,comp);
                tcommands.add(new C_assert(comp));
                
                if (!ti.tsym.type.isParameterized() && !tj.tsym.type.isParameterized() ) {
                    if (ti.isPrimitive() && tj.isPrimitive()) b = types.isSameType(ti, tj);
                    else b = types.isSubtype(ti,tj);

                    comp = F.fcn(F.symbol(JMLSUBTYPE), jmlTypeSymbol(ti), jmlTypeSymbol(tj));
                    if (!b) comp = F.fcn(notSym,comp);
                    tcommands.add(new C_assert(comp));
                    comp = F.fcn(F.symbol(JMLSUBTYPE), F.fcn(MAKEJMLARRAYsym,jmlTypeSymbol(ti)), F.fcn(MAKEJMLARRAYsym,jmlTypeSymbol(tj)));
                    if (!b) comp = F.fcn(notSym,comp);
                    tcommands.add(new C_assert(comp));
                }
                if (countj > counti && !ti.tsym.type.isParameterized() && !tj.tsym.type.isParameterized()) {
                    boolean bb;
                    if (ti.isPrimitive() && tj.isPrimitive()) bb = !types.isSameType(ti, tj);
                    else bb = types.isSubtype(types.erasure(tj),types.erasure(ti));
                    String sti = "T_" + typeString(ti);
                    String stj = "T_" + typeString(tj);
                    if (b) {
                        // forall Exception e; e instanceof ti ==> e instanceof tj
                        addCommand(smt,"(assert (forall ((e REF)) (=> ("+JAVASUBTYPE+" (javaTypeOf e) "+sti+") ("+JAVASUBTYPE+" (javaTypeOf e) "+stj+")) )))");
                    } else if (bb) {
                        // forall Exception e; e instanceof tj ==> e instanceof ti
                        addCommand(smt,"(assert (forall ((e REF)) (=> ("+JAVASUBTYPE+" (javaTypeOf e) "+stj+") ("+JAVASUBTYPE+" (javaTypeOf e) "+sti+")) )))");
                    } else if (!ti.isInterface() && !tj.isInterface()) {
                        // forall Exception e; !(e instanceof ti) || !(e instanceof tj)
                        addCommand(smt,"(assert (forall ((e REF)) (or (not ("+JAVASUBTYPE+" (javaTypeOf e) "+sti+")) (not ("+JAVASUBTYPE+" (javaTypeOf e) "+stj+")) )))");
                    }
                }
            }
        }
        if (quantOK) {
            // Transitivity of Java subtype
            // Note: We try to avoid needing this (because it is quantified) 
            // by instantiating all the subtype
            // relationships of all of the known types, but it is still needed sometimes.
            // An example is catching exceptions thrown from a method: The callee
            // declares a thrown exception, but the actual exception is an unknown
            // subclass (t1) of the declared type (t2). A catch block that catches
            // exception (t3) that is a superclass of t2 (t2 is a subclass of t3)
            // must catch t1 - so we need to infer that t1 is a subclass of t3.
            //
            // So far we don't seem to need transitivity of JML types (TODO)
            List<IDeclaration> params = new LinkedList<IDeclaration>();
            params.add(F.declaration(F.symbol("t1"),javaTypeSort));
            params.add(F.declaration(F.symbol("t2"),javaTypeSort));
            params.add(F.declaration(F.symbol("t3"),javaTypeSort));
            IExpr e = F.forall(params, 
                    F.fcn(F.symbol("=>"), 
                          F.fcn(andSym, 
                                  F.fcn(F.symbol(JAVASUBTYPE),F.symbol("t1"),F.symbol("t2")),
                                  F.fcn(F.symbol(JAVASUBTYPE),F.symbol("t2"),F.symbol("t3"))
                                  ),
                          F.fcn(F.symbol(JAVASUBTYPE),F.symbol("t1"),F.symbol("t3"))
                          ));
            tcommands.add(new C_assert(e));
        }
        if (quantOK) {
            // Transitivity of JML subtype
            // Note: We try to avoid needing this (because it is quantified) 
            // by instantiating all the subtype
            // relationships of all of the known types, but it is still needed sometimes.
            // An example is catching exceptions thrown from a method: The callee
            // declares a thrown exception, but the actual exception is an unknown
            // subclass (t1) of the declared type (t2). A catch block that catches
            // exception (t3) that is a superclass of t2 (t2 is a subclass of t3)
            // must catch t1 - so we need to infer that t1 is a subclass of t3.
            //
            // So far we don't seem to need transitivity of JML types (TODO)
            List<IDeclaration> params = new LinkedList<IDeclaration>();
            params.add(F.declaration(F.symbol("t1"),jmlTypeSort));
            params.add(F.declaration(F.symbol("t2"),jmlTypeSort));
            params.add(F.declaration(F.symbol("t3"),jmlTypeSort));
            IExpr e = F.forall(params, 
                    F.fcn(F.symbol("=>"), 
                          F.fcn(andSym, 
                                  F.fcn(F.symbol(JMLSUBTYPE),F.symbol("t1"),F.symbol("t2")),
                                  F.fcn(F.symbol(JMLSUBTYPE),F.symbol("t2"),F.symbol("t3"))
                                  ),
                          F.fcn(F.symbol(JMLSUBTYPE),F.symbol("t1"),F.symbol("t3"))
                          ));
            tcommands.add(new C_assert(e));
        }
        
        List<IExpr> javatypelist = new LinkedList<IExpr>();
        for (Type t: ordered) {
            if (jmltypes.isJmlType(t)) continue;
            if (t.getTag() != TypeTag.TYPEVAR && t.getTag() != TypeTag.WILDCARD) {
                javatypelist.add(javaTypeSymbol(t));
            }
        }
        tcommands.add(new C_assert(F.fcn(distinctSym, javatypelist)));
        List<IExpr> jmltypelist = new LinkedList<IExpr>();
        HashSet<String> strs = new HashSet<>();
        for (IExpr e: javaParameterizedTypes.values()) {
            if (strs.add(e.toString())) jmltypelist.add(e);
        }
        tcommands.add(new C_assert(F.fcn(distinctSym, jmltypelist)));

        for (int i=1; i<=wildcardCount; ++i) {
            ISymbol sym = F.symbol("JMLTV_"+"WILD"+i);
            tcommands.add(0,new C_declare_fun(sym,emptyList,jmlTypeSort));
        }

        // Add all the type definitions into the command script before all the uses
        // of the types in the various basic block translations
        commands = saved;
        commands.addAll(loc,tcommands);

    }
    
    /** This is called by visit methods, and super.scan calls accept methods;
     * clients should call scan instead of accept so that there is a common
     * processing point as well as the type-specific processing in accept methods.
     */
    @Override
    public void scan(JCTree t) {
        result = null;
        if (t != null) {
            super.scan(t);
            if (result != null) {
                // This mapping is used in associating original source code 
                // sub-expressions with SMT expressions that give their values
                // in a counterexample.
                if (t instanceof JCExpression) bimap.put((JCExpression)t, result);
                else if (t instanceof JmlVariableDecl) {
                    JCIdent id = ((JmlVariableDecl)t).ident;
                    bimap.put(id, result);
                }
            }
        }
    }
    
    // TODO - want to be able to produce AUFBV programs as well
    // TODO - this converts the whole program into one big SMT program
    //  - might want the option to produce many individual programs, i.e.
    //  one for each assertion, or a form that accommodates push/pop/coreids etc.
    
    public SMT smt;
    
    public ICommand.IScript convert(BasicProgram program, SMT smt, boolean useBV) {
    	this.smt = smt;
        script = new Script();
        this.useBV = useBV;
        this.useFP = JmlOption.useFPTheory(context);
        this.fpr = useFP ? null : new FpRealModel(this, "datatype".equals(JmlOption.FPREAL_ENCODING.value(context)));
        fpValueDeclared = false;
        ICommand c;
        startCommands = new LinkedList<ICommand>();
        commands = new LinkedList<ICommand>();
        cdivqDeclared = cmodqDeclared = false;
        lockOrderDeclared = lockMaxDeclared = false;
        fpBitsDeclared[0] = fpBitsDeclared[1] = false;
        fpBitsCount = 0;
        nanSignDeclared = false;
        nanSignCount = 0;
        fpRoundDeclared[0] = fpRoundDeclared[1] = false;
        groundFPs.clear();
        groundDivMods.clear();
        recursiveFunctions.clear();
        collectDefinitions(program);
        mixed = !useBV && "mixed".equals(JmlOption.ESC_BV.value(context));
        classifier = mixed ? new IntClassifier(program) : null;
        mixedBV = mixed && classifier.anyBV();
        
        // FIXME - use factory for the commands?
        // set any options
        c = new C_set_option(F.keyword(":produce-models"),F.symbol("true"));
        startCommands.add(c);
        String prover = JmlOption.PROVER.value(context);
        // In cvc5's default array mode, the model after an 'unknown' answer can contradict the assertions,
        // so no failing assertion is found (#1043)
        if (prover != null && prover.startsWith("cvc5")) startCommands.add(command(smt,"(set-option :arrays-exp true)"));
        
        // set the logic
        String s = JmlOption.LOGIC.value(context);
        if (useBV && !"ALL".equals(s)) s = "QF_AUFBV";
        c = new C_set_logic(F.symbol(s));
        startCommands.add(c);
        
        // z3 options (both off unless --z3 turns them on); other solvers do not use them
        if (prover == null || prover.startsWith("z3")) {
            startCommands.add(command(smt,"(set-option :AUTO_CONFIG " + JmlOption.z3Setting(context, "autoconf") + ")"));
            startCommands.add(command(smt,"(set-option :smt.MBQI " + JmlOption.z3Setting(context, "mbqi") + ")"));
        }

        // add background statements
        // declare the sorts we use to model Java+JML
        // (declare-sort REF 0)
        c = new C_declare_sort(F.symbol(REF),zero);
        startCommands.add(c);
        // define NULL as a REF: (declare-fun NULL () REF)
        c = new C_declare_fun(nullSym,emptyList, refSort);
        startCommands.add(c);
        if (useBV || mixedBV) {
            c = command(smt,"(define-sort |#BV32#| () (_ BitVec 32))");
            startCommands.add(c);
            c = command(smt,"(define-sort |#BV64#| () (_ BitVec 64))");
            startCommands.add(c);
            c = command(smt,"(define-sort |#BV16#| () (_ BitVec 16))");
            startCommands.add(c);
        }

        c = command(smt, useBV ? "(define-sort SEQ (E) (Array |#BV32#| E))" : "(define-sort SEQ (E) (Array Int E))");
        startCommands.add(c);
        c = command(smt, "(define-sort SET (E) (Array E Bool))");
        startCommands.add(c);
        c = command(smt, "(define-sort MAP (K E) (Array K E))");
        startCommands.add(c);
        c = command(smt, useBV ? "(define-sort ARRAY (E) (Array |#BV32#| E))" : "(define-sort ARRAY (E) (Array Int E))");
        startCommands.add(c);
        if (useStrings) {
            startCommands.add(command(smt, "(define-sort STRINGJML () String)"));
        } else {
            c = command(smt, useBV ? "(define-sort STRINGJML ( ) (Array |#BV32#| |#BV16#| ))" : "(define-sort STRINGJML ( ) (Array Int Int))");
            startCommands.add(c);
        }
        c = new C_declare_fun(nullStringSym,emptyList, stringSort);
        startCommands.add(c);
//        // define THIS 
//        c = new C_declare_fun(thisSym,emptyList, convertSort());
//        startCommands.add(c);
        if (useStrings) {
            // A character of a \string is its code; out of range it is unspecified, as in the array model,
            // though the same for every string, as string.jml's invariant says
            startCommands.add(command(smt, "(define-fun " + concat + " ((a String)(b String)) String (str.++ a b))"));
            startCommands.add(command(smt, "(define-fun " + stringlt + " ((a String)(b String)) Bool (str.< a b))"));
            startCommands.add(command(smt, "(declare-fun " + stringOOB + " (Int) Int)"));
            startCommands.add(command(smt, "(define-fun " + stringAt + " ((s String)(i Int)) Int (ite (and (<= 0 i) (< i (str.len s))) (str.to_code (str.at s i)) (" + stringOOB + " i)))"));
        } else {
            // define stringConcat: (declare-fun stringConcat (REF,REF) REF)
            c = new C_declare_fun(F.symbol(concat),Arrays.asList(stringSort,stringSort), stringSort);
            startCommands.add(c);
            c = new C_declare_fun(F.symbol(stringlt),Arrays.asList(stringSort,stringSort), boolSort);
            startCommands.add(c);
        }
        {
            var decls = new LinkedList<IDeclaration>();
            decls.add(F.declaration(F.symbol("i"), stringSort));
            decls.add(F.declaration(F.symbol("j"), stringSort));
            c = new C_define_fun(F.symbol(stringle),decls, boolSort, F.fcn(orSym, F.fcn(eqSym, F.symbol("i"), F.symbol("j")), F.fcn(F.symbol(stringlt), F.symbol("i"), F.symbol("j"))));
            startCommands.add(c);
            c = new C_define_fun(F.symbol(stringgt),decls, boolSort, F.fcn(F.symbol(stringlt), F.symbol("j"), F.symbol("i")));
            startCommands.add(c);
            c = new C_define_fun(F.symbol(stringge),decls, boolSort, F.fcn(F.symbol(stringle), F.symbol("j"), F.symbol("i")));
            startCommands.add(c);
        }
        {
        	// define stringLength: (declare-fun stringLength (String) Int)
        	if (useStrings) c = command(smt, "(define-fun stringLength ((s String)) Int (str.len s))");
        	else c = new C_declare_fun(F.symbol("stringLength"),Arrays.asList(stringSort), useBV ? bv32Sort : intSort); // FIXME - not sure this =is used
        	startCommands.add(c);
        }
        // THIS != NULL: (assert (distinct THIS NULL))
        //c = new C_assert(F.fcn(distinctSym, thisSym, nullSym)); // SMT defined name
        //commands.add(c);
        // (assert __JMLlength () (Array REF Int))
        {
        	c = new C_declare_fun(lengthSym,
        			emptyList, 
        			F.createSortExpression(arraySym,refSort,useBV ? bv32Sort : intSort)
        			);
        	commands.add(c);  // FIXME - is this a duplicate ?
            // array lengths are always non-negative
        	if (quantOK) {
        	    if (useBV) addCommand(smt,"(assert (forall ((o "+REF+")) (bvsge (select "+arrayLength+" o) #x00000000)))");
        	    else addCommand(smt,"(assert (forall ((o "+REF+")) (>= (select "+arrayLength+" o) 0)))");
        	}
        }
        {
//        	c = new C_declare_fun(stringLengthSym,
//        			emptyList, 
//        			F.createSortExpression(arraySym,stringSort,useBV ? bv32Sort : intSort)
//        			);
//        	commands.add(c);  // FIXME - is this a duplicate ?
            // string lengths are always non-negative (the Strings theory's str.len is so by definition)
        	if (quantOK && !useStrings) {
        	    if (useBV) addCommand(smt,"(assert (forall ((o STRINGJML)) (bvsge ("+stringLengthSym+" o) #x00000000)))");
        	    else addCommand(smt,"(assert (forall ((o STRINGJML)) (>= ("+stringLengthSym+" o) 0)))");
        	}
        }

            // result of string concatenation is always non-null
        //if (quantOK) addCommand(smt,"(assert (forall ((s1 "+stringSort+")(s2 "+stringSort+")) (distinct ("+concat+" s1 s2) "+NULLSTRING+")))");

        // The following functions model aspects of Java+JML;
        // The strings here are arbitrary except that they must not conflict with 
        // identifiers from the Java program as mapped into SMT identifiers
        List<ISort> args = Arrays.asList(refSort); // List of one element 
        {
        	c = new C_declare_fun(F.symbol("asIntArray"),args, F.createSortExpression(arraySym,intSort,intSort));
        	commands.add(c);
            c = new C_declare_fun(F.symbol("asREFArray"),args, F.createSortExpression(arraySym,intSort,refSort));
            commands.add(c);
        	c = new C_declare_fun(F.symbol("intValue"),args, intSort);
        	commands.add(c);
        }
        c = new C_declare_fun(F.symbol("booleanValue"),args, boolSort);
        commands.add(c);
        if (useFP) {
            commands.add(new C_declare_fun(F.symbol("floatValue"),args, float32Sort));
            commands.add(new C_declare_fun(F.symbol("doubleValue"),args, float64Sort));
        }
//        if (!useBV) {
//        	c = new C_declare_fun(lengthSym,
//        			Arrays.asList(new ISort[]{refSort}), 
//        			intSort);
//        	commands.add(c);
//        }
        
        // Constants
        if (useBV || mixedBV) {
            addCommand(smt,"(define-fun |#max32BV#| () |#BV32#| #x7fffffff)");
            addCommand(smt,"(define-fun |#min32BV#| () |#BV32#| #x80000000)");
            addCommand(smt,"(define-fun |#zero32BV#| () |#BV32#| #x00000000)");
            addCommand(smt,"(define-fun |#max64BV#| () |#BV64#| #x7fffffffffffffff)");
            addCommand(smt,"(define-fun |#min64BV#| () |#BV64#| #x8000000000000000)");
            addCommand(smt,"(define-fun |#zero64BV#| () |#BV64#| #x0000000000000000)");
        }
        if (!useBV) {
            addCommand(smt,"(define-fun |#is_byte#| ((x Int)) Bool (and (<= (- " + -Byte.MIN_VALUE + ") x) (<= x " + Byte.MAX_VALUE + ")) )");
            addCommand(smt,"(define-fun |#is_short#| ((x Int)) Bool (and (<= (- " + -Short.MIN_VALUE + ") x) (<= x " + Short.MAX_VALUE + ")) )");
            addCommand(smt,"(define-fun |#is_char#| ((x Int)) Bool (and (<= 0 x) (<= x " + Short.toUnsignedInt((short)Character.MAX_VALUE) + ")) )");
            addCommand(smt,"(define-fun |#is_int#| ((x Int)) Bool (and (<= (- " + -(long)Integer.MIN_VALUE + ") x) (<= x " + Integer.MAX_VALUE + ")) )");
            addCommand(smt,"(define-fun |#is_long#| ((x Int)) Bool (and (<= (- " + Long.toString(Long.MIN_VALUE).substring(1) + ") x) (<= x " + Long.MAX_VALUE + ")) )");
            addCommand(smt,"(define-fun |#big8#| () Int 256)");
            addCommand(smt,"(define-fun |#big16#| () Int 65536)");
            addCommand(smt,"(define-fun |#big32#| () Int 4294967296)");
            addCommand(smt,"(define-fun |#big64#| () Int (* 4294967296 4294967296))");
            addCommand(smt,"(define-fun |#max8#| () Int 127)");
            addCommand(smt,"(define-fun |#min8#| () Int (- 128))");
            addCommand(smt,"(define-fun |#max16#| () Int 32767)");
            addCommand(smt,"(define-fun |#min16#| () Int (- 32768))");
            addCommand(smt,"(define-fun |#max32#| () Int 2147483647)");
            addCommand(smt,"(define-fun |#min32#| () Int (- 2147483648))");
            addCommand(smt,"(define-fun |#max64#| () Int (- (* 2147483648 4294967296) 1))");
            addCommand(smt,"(define-fun |#min64#| () Int (- (* 2147483648 4294967296)))");
        }
        
        // Predicates to check for over/underflow - note different predicates for BV vs. Int arithmetic
        if (useBV || mixedBV) {
            addCommand(smt,"(define-fun |#isAddOverflow32BV#| ((x |#BV32#|) (y |#BV32#|)) Bool (and (bvsge x |#zero32BV#|) (bvsge y |#zero32BV#|) (bvslt (bvadd x y) |#zero32BV#|)))");
            addCommand(smt,"(define-fun |#isAddOverflow64BV#| ((x |#BV64#|) (y |#BV64#|)) Bool (and (bvsge x |#zero64BV#|) (bvsge y |#zero64BV#|) (bvslt (bvadd x y) |#zero64BV#|)))");
            addCommand(smt,"(define-fun |#isAddUnderflow32BV#| ((x |#BV32#|) (y |#BV32#|)) Bool (and (bvsle x |#zero32BV#|) (bvsle y |#zero32BV#|) (bvsgt (bvadd x y) |#zero32BV#|)))");
            addCommand(smt,"(define-fun |#isAddUnderflow64BV#| ((x |#BV64#|) (y |#BV64#|)) Bool (and (bvsle x |#zero64BV#|) (bvsle y |#zero64BV#|) (bvsgt (bvadd x y) |#zero64BV#|)))");
            addCommand(smt,"(define-fun |#isSubOverflow32BV#| ((x |#BV32#|) (y |#BV32#|)) Bool (and (bvsge x |#zero32BV#|) (bvsle y |#zero32BV#|) (bvslt (bvsub x y) |#zero32BV#|)))");
            addCommand(smt,"(define-fun |#isSubOverflow64BV#| ((x |#BV64#|) (y |#BV64#|)) Bool (and (bvsge x |#zero64BV#|) (bvsle y |#zero64BV#|) (bvslt (bvsub x y) |#zero64BV#|)))");
            addCommand(smt,"(define-fun |#isSubUnderflow32BV#| ((x |#BV32#|) (y |#BV32#|)) Bool (and (bvsle x |#zero32BV#|) (bvsge y |#zero32BV#|) (bvsgt (bvsub x y) |#zero32BV#|)))");
            addCommand(smt,"(define-fun |#isSubUnderflow64BV#| ((x |#BV64#|) (y |#BV64#|)) Bool (and (bvsle x |#zero64BV#|) (bvsge y |#zero64BV#|) (bvsgt (bvsub x y) |#zero64BV#|)))");
            addCommand(smt,"(define-fun |#isMulOverflow32BV#| ((x |#BV32#|) (y |#BV32#|)) Bool (let ((prod (bvmul x y))) (and (distinct y #x00000000) (= x (bvsdiv prod y)))))");
        }
        if (!useBV) {
//            addCommand(smt,"(define-fun |#isAddOverflow32#| ((x Int) (y Int)) Bool (> (+ x y) |#max32#|))");
//            addCommand(smt,"(define-fun |#isAddOverflow64#| ((x Int) (y Int)) Bool (> (+ x y) |#max64#|))");
//            addCommand(smt,"(define-fun |#isAddUnderflow32#| ((x Int) (y Int)) Bool (< (+ x y) |#min32#|))");
//            addCommand(smt,"(define-fun |#isAddUnderflow64#| ((x Int) (y Int)) Bool (< (+ x y) |#min64#|))");
//            addCommand(smt,"(define-fun |#isSubOverflow32#| ((x Int) (y Int)) Bool (> (- x y) |#max32#|))");
//            addCommand(smt,"(define-fun |#isSubOverflow64#| ((x Int) (y Int)) Bool (> (- x y) |#max64#|))");
//            addCommand(smt,"(define-fun |#isSubUnderflow32#| ((x Int) (y Int)) Bool (< (- x y) |#min32#|))");
//            addCommand(smt,"(define-fun |#isSubUnderflow64#| ((x Int) (y Int)) Bool (< (- x y) |#min64#|))");
//            addCommand(smt,"(define-fun |#isMulOverflow32#| ((x Int) (y Int)) Bool (let ((prod (* x y))) (or (> prod |#max32#|) (< prod |#min32#|))))");
            addCommand(smt,"(define-fun |#isMul32ok#| ((x Int) (y Int)) Bool (let ((prod (* x y))) (and (<= |#min32#| prod ) (<= prod |#max32#|) )))");
            addCommand(smt,"(define-fun |#isMul64ok#| ((x Int) (y Int)) Bool (let ((prod (* x y))) (and (<= |#min64#| prod ) (<= prod |#max64#|) )))");
//            // Int arithmetic operations to do wrap-around operations
//            addCommand(smt,"(define-fun |#addWrap32#| ((x Int) (y Int)) Int (let ((sum (+ x y))) (ite (> sum |#max32#|) (- sum |#big32#|) (ite (< sum |#max32#|) (+ sum |#big32#|) sum)))))");
//            addCommand(smt,"(define-fun |#addWrap64#| ((x Int) (y Int)) Int (let ((sum (+ x y))) (ite (> sum |#max64#|) (- sum |#big64#|) (ite (< sum |#max64#|) (+ sum |#big64#|) sum)))))");
            // Java's narrowing conversions of integral values: the value modulo 2^n, in the target type's range.
            // A value already in range is returned directly, so that the prover needs no reasoning about mod
            // when the range is known (#1018)
            addCommand(smt,"(define-fun |#trunc64s#| ((x Int)) Int (ite (and (<= |#min64#| x) (<= x |#max64#|)) x (let ((m (mod x |#big64#|))) (ite (<= m |#max64#|) m (- m |#big64#|)))))");
            addCommand(smt,"(define-fun |#trunc32s#| ((x Int)) Int (ite (and (<= |#min32#| x) (<= x |#max32#|)) x (let ((m (mod x |#big32#|))) (ite (<= m |#max32#|) m (- m |#big32#|)))))");
            addCommand(smt,"(define-fun |#trunc16u#| ((x Int)) Int (ite (and (<= 0 x) (< x |#big16#|)) x (mod x |#big16#|)))"); // char is unsigned
            addCommand(smt,"(define-fun |#trunc16s#| ((x Int)) Int (ite (and (<= |#min16#| x) (<= x |#max16#|)) x (let ((m (mod x |#big16#|))) (ite (<= m |#max16#|) m (- m |#big16#|)))))");
            addCommand(smt,"(define-fun |#trunc8s#| ((x Int)) Int (ite (and (<= |#min8#| x) (<= x |#max8#|)) x (let ((m (mod x |#big8#|))) (ite (<= m |#max8#|) m (- m |#big8#|)))))");
            // Java's conversion of a floating-point (or \real) value, already rounded toward zero, to int or long:
            // the value clamped to the type's range (#1018)
            addCommand(smt,"(define-fun |#clamp32#| ((x Int)) Int (ite (< x |#min32#|) |#min32#| (ite (< |#max32#| x) |#max32#| x)))");
            addCommand(smt,"(define-fun |#clamp64#| ((x Int)) Int (ite (< x |#min64#|) |#min64#| (ite (< |#max64#| x) |#max64#| x)))");

            addCommand(smt,"(define-fun |#cdiv#| ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (div (- a) (- b))))");
            addCommand(smt,"(define-fun |#cmod#| ((a Int) (b Int)) Int (- a (* b (|#cdiv#| a b))))"); // Java %: the sign of the dividend
            addCommand(smt,"(define-fun |#inRange32#| ((a Int)) Bool (and (<= |#min32#| a) (<= a |#max32#|)))");
            addCommand(smt,"(define-fun |#add32ok#| ((a Int) (b Int)) Bool (|#inRange32#| (+ a b)) )");
            addCommand(smt,"(define-fun |#add32#| ((a Int) (b Int)) Int (let ((p (+ a b))) (ite (|#inRange32#| p) p (ite (< |#max32#| p) (- p |#big32#|) (+ p |#big32#|)))))");
            addCommand(smt,"(define-fun |#mul32ok#| ((a Int) (b Int)) Bool (|#inRange32#| (* a b)) )");
            addCommand(smt,"(define-fun |#mul32#| ((a Int) (b Int)) Int (let ((p (* a b))) (ite (|#inRange32#| p) p (+ (mod (- p |#min32#|) |#big32#|) |#min32#|) )))");
            addCommand(smt,"(define-fun |#inRange64#| ((a Int)) Bool (and (<= |#min64#| a) (<= a |#max64#|)))");
            addCommand(smt,"(define-fun |#add64ok#| ((a Int) (b Int)) Bool (|#inRange64#| (+ a b)) )");
            addCommand(smt,"(define-fun |#add64#| ((a Int) (b Int)) Int (let ((p (+ a b))) (ite (|#inRange64#| p) p (ite (< |#max64#| p) (- p |#big64#|) (+ p |#big64#|)))))");
            addCommand(smt,"(define-fun |#mul64ok#| ((a Int) (b Int)) Bool (|#inRange64#| (* a b)) )");
            addCommand(smt,"(define-fun |#mul64#| ((a Int) (b Int)) Int (let ((p (* a b))) (ite (|#inRange64#| p) p (+ (mod (- p |#min64#|) |#big64#|) |#min64#|) )))");
        }
        
        addReals(smt);
        addRange(smt);
        
        int loc = addTypeModel(smt);
        
        // List types that we always want defined in the SMT script, whether
        // or not they are explicitly used in the input program 
        addType(syms.objectType);
        addType(syms.exceptionType);
        addType(syms.runtimeExceptionType);
        
        // The 'defined' set holds all Names that have already had SMT definitions issued
        // We have already defined some names - record that fact.
        
        defined.add(this_);
        defined.add(arrayLength);
        
        // Add the rest that are recorded in the basic block program
        for (JCIdent id: program.declarations) {
            //System.out.println("PDECL " + id);
            addConstant(id);
//            if (defined.add(id.name)) {
//                try {
//                    ISort sort = convertSort(id.type);
//                    String nm = id.name.toString();
//                    // FIXME - I don't think 'this' should ever get this far
//                    if (id.sym.owner instanceof Symbol.ClassSymbol && !Utils.instance(context).isJMLStatic(id.sym) && !id.sym.name.toString().equals("this")) {
//                        // The name is a non-static field of a class, so the sort is an SMT Array
//                        sort = F.createSortExpression(arraySym,refSort,sort);
//                    } else if (nm.startsWith(arrays_)) {
//                        // FIXME - review modeling of arrays
//                        sort = convertSort(((Type.ArrayType)id.type).getComponentType());
//                        sort = F.createSortExpression(arraySym,useBV ? bv32Sort : intSort,sort); // The type of the index is Int
//                        sort = F.createSortExpression(arraySym,refSort,sort);
//                    }
//                    ISymbol sym = F.symbol(nm);
//                    c = new C_declare_fun(sym,emptyList,sort);
//                    commands.add(c);
//                    bimap.put(id,sym);
//                } catch (RuntimeException ee) {
//                    // skip - error already issued// FIXME - better error recovery?
//                }
//            }
        }
        
        findRecursiveFcns(program);

        // The program's background assertions, after the declarations of the variables they use
        for (JCExpression e: program.background()) {
            try {
                commands.add(new C_assert(convertExpr(e)));
            } catch (RuntimeException ee) {
                // skip - error already issued // FIXME - better error recovery?
            }
        }

        // add definitions
        for (BasicProgram.Definition e: program.definitions()) {
            boolean outer = useBV;
            try {
                if (mixed) useBV = classifier.isBV(e.id);
                IExpr value = convertExpr(e.value);
                ISymbol sym = F.symbol(e.id.toString());
                c = new C_define_fun(sym,
                        new LinkedList<IDeclaration>(),
                        convertSort(e.id.type),
                        value);
                commands.add(c);
                bimap.put(e.id,sym);
            } catch (RuntimeException ee) {
                // skip - error already issued // FIXME - better error recovery?
            } finally {
                useBV = outer;
            }
        }
        
        // Because blocks have forward references to later blocks, but
        // backward references to variables in earlier blocks, we declare
        // all the block variables first
        for (BasicProgram.BasicBlock b: program.blocks()) {
            ICommand cc = new C_declare_fun(F.symbol(b.id.toString()), emptyList, F.Bool());
            commands.add(cc);
        }
        
        // add blocks
        for (BasicProgram.BasicBlock b: program.blocks()) {
            convertBasicBlock(b);
        }
        
        if (realSort != null) {
            ICommand cc = command(smt, "(define_fun toward_zero ((r Real)) Int (ite (>= r (/ (to_real 0) (to_real 1))) (to_int r) (- 0 (to_int (- 0.0 r)))))"); 
            startCommands.add(cc);
        }
        {
            // Add an assertion that negates the start block id
            LinkedList<IExpr> argss = new LinkedList<IExpr>();
            argss.add(F.symbol(program.startId().name.toString()));
            IExpr negStartID = F.fcn(notSym, argss);
            ICommand cc = new C_assert(negStartID);
            commands.add(cc);
        }
        
        if (!functionSymbols.isEmpty()){
            List<IExpr> dargs = new LinkedList<IExpr>();
            dargs.addAll(functionSymbols.values());
            dargs.add(nullSym);
            IExpr f = F.fcn(distinctSym, dargs);
            commands.add(new C_assert(f));
        }
        addTypeRelationships(loc,smt);
        linkGroundDivMods();
        linkGroundFPs();
        
        script.commands().addAll(startCommands);
        script.commands().addAll(commands);
        commands = script.commands();
        
        // (push 1)
        ICommand cc = new C_push(F.numeral(1));
        commands.add(cc);
        // (assert (= __JML_AssumeCheck 0)) 
        IExpr.ILiteral z = !useBV ? zero : F.hex("00000000");
        cc = new C_assert(F.fcn(eqSym,F.symbol(Strings.feasCheckVar),z));
        commands.add(cc);
        // (push 1)
        cc = new C_push(F.numeral(1));
        commands.add(cc);
        // (check-sat)
        cc = new C_check_sat();
        commands.add(cc);
        
        return script;
    }
    
    protected void addConstant(JCIdent id) {
        if (id.toString().contains("internal")) {
            Type t = id.type;
            //System.out.println("ADDCONST " + id + " " + t);
            //System.out.println("  ADDCTYEPES " + (t==BIGINT.type) + " " + (t.tsym == BIGINT) + " " + BIGINT + " " + t.hashCode() + " " + BIGINT.hashCode());
        }
        String nm = makePQBarEnclosedString(id);

        //String nm = makeBarEnclosedString(id.name.toString());
        if (defined.add(nm)) {
            boolean outer = useBV;
            if (mixed) useBV = classifier.isBV(id);
            try {
                ISort sort = convertSort(id.type);
                // FIXME - I don't think 'this' should ever get this far
                if (id.sym != null && id.sym.owner instanceof Symbol.ClassSymbol && !Utils.instance(context).isJMLStatic(id.sym) && !id.sym.name.toString().equals("this")) {
                    // The name is a non-static field of a class, so the sort is an SMT Array
                    sort = F.createSortExpression(arraySym,convertSort(id.sym.owner.type),sort);
                } else if (id.type instanceof BasicBlocker2.Array2Type) {
                    sort = convertSort(((BasicBlocker2.Array2Type)id.type).componentType);
                    ISort index = convertSort(((BasicBlocker2.Array2Type)id.type).indexType);
                    sort = F.createSortExpression(arraySym,index,sort);
                    sort = F.createSortExpression(arraySym,refSort,sort);
                } else if (nm.startsWith(arrays_)) {
                    // FIXME - review modeling of arrays
                    sort = convertSort(((Type.ArrayType)id.type).getComponentType());
                    sort = F.createSortExpression(arraySym,useBV && !mixed ? bv32Sort : intSort,sort); // The type of the index is Int
                    sort = F.createSortExpression(arraySym,refSort,sort);
                }
                ISymbol sym = F.symbol(nm);
                ICommand c = new C_declare_fun(sym,emptyList,sort);
                commands.add(c);
                bimap.put(id,sym);
            } catch (RuntimeException ee) {
                // skip - error already issued// FIXME - better error recovery?
            } finally {
                useBV = outer;
            }
        }
    }
    
    protected boolean addConstant(ISymbol sym, ISort sort, JCExpression expr) {
        String s = sym.toString();
        boolean isnew = defined.add(s);
        if (isnew) {
            ICommand c = new C_declare_fun(sym,emptyList,sort);
            startCommands.add(c);
            bimap.put(expr,sym);
        }
        return isnew;
    }
    
    /** Adds a command expressed as a string */
    protected ICommand command(SMT smt, String command) {
        try {
            Configuration cf = smt.smtConfig;
            ICommand c = cf.smtFactory.createParser(cf,cf.smtFactory.createSource(command,null)).parseCommand();
            return c;
        } catch (Exception e) {
            Utils.debugOut().println("BAD COMMAND: " + command);
            throw new RuntimeException(e);
        }
    }
    
    /** Parses an expression */
    protected IExpr parse(SMT smt, String expr) {
        try {
            Configuration cf = smt.smtConfig;
            IExpr e = cf.smtFactory.createParser(cf,cf.smtFactory.createSource(expr,null)).parseExpr();
            return e;
        } catch (Exception e) {
            Utils.debugOut().println("BAD EXPR: " + expr);
            throw new RuntimeException(e);
        }
    }
    
    /** Adds a command expressed as a string */
    protected void addCommand(SMT smt, String command) {
        commands.add(command(smt,command));
    }
    
    /** Appends a command to the current command list */
    protected void addCommand(ICommand command) {
        commands.add(command);
    }
    
    protected ICommand makeCommand(SMT smt, String command) {
        return command(smt,command);
    }
    
    /** The name of a class within SMT names: '_' is replaced by '~', which is not legal in a Java identifier, so that
     * joining it with other names by '_' (or replacing '.' by '_') cannot give two declarations the same name (#1207).
     * Local and anonymous classes have no qualified name, so their flat name is used. */
    public static String className(Symbol sym) {
        if (!(sym instanceof Symbol.ClassSymbol c)) return sym.toString();
        String s = (c.isDirectlyOrIndirectlyLocal() || c.fullname.isEmpty() ? c.flatname : c.fullname).toString().replace('_', '~');
        if (s.equals("arrays")) return "arrays~"; // arrays_ begins the names of the array heaps
        // Type names are used without | |, and then may only have ASCII characters
        if (s.chars().allMatch(ch -> ch < 128)) return s;
        StringBuilder sb = new StringBuilder();
        for (char ch: s.toCharArray()) {
            if (ch < 128) sb.append(ch); else sb.append('@').append(Integer.toHexString(ch)).append('@');
        }
        return sb.toString();
    }

    /** The String that is the encoding of a given Type */
    // Note: Various SMT solvers do not yet handle special characters 
    // properly - some do not like the vertical bar quotes and some don't like
    // periods.
    public String typeString(Type t) {
        if (t.getTag() == TypeTag.ARRAY){
            return typeString(((ArrayType)t).elemtype) + "_A_";
        }
        String r = className(t.tsym);
        //System.out.println("TYPESTRING " + t + " " + t.tsym + " " + t.tsym.name + " " + r);
        return r.replace('.', '_');
    }
    
    /** Returns an SMT Symbol representing the given Java type */
    public IExpr javaTypeSymbol(Type t) {
        //String s = "|T_" + t.toString() + "|";
        if (t.getTag() == TypeTag.ARRAY) {
            Type comptype = ((Type.ArrayType)t).getComponentType();
            IExpr e = javaTypeSymbol(comptype);
            return F.fcn(F.symbol(MAKEJAVAARRAYTYPE),e);
        }
        if (t.getTag() == TypeTag.BOT) t = syms.objectType;
        else if (!t.isPrimitiveOrVoid()) t = t.tsym.erasure(jmltypes);
        
        String s = "T_" + typeString(t);
        return F.symbol(s);
    }
    
    private int wildcardCount = 0;
    
    // Creates an SMT sort symbol for extension types (or maps to a SMT native sort)
    public ISort sortSymbol(Type t) {
        return F.createSortExpression(sortId(t));
    }
    
    // Creates an SMT sort id for extension types (or maps to a SMT native sort)
    public ISymbol sortId(Type t) {
        if (t.toString().equals("\\range")) return F.symbol(rangeTypeName);
        return F.symbol("S_" + t.tsym.toString());
    }
    
    // FIXME - should really use a TYpe visitor here
    // FIXME - the treatment of wildcards is a hack - need to understand the variety of wildcard types better
    /** Returns an SMT IExpr representing the given JML type */
    public IExpr jmlTypeSymbol(Type t) {
        t = t.stripMetadata();
        if (jmltypes.isJmlType(t)) {
            //System.out.println("JMLTYPESYMBOL " + t + " " + t.tsym.getSimpleName().toString());
            if (!t.isParameterized()) return F.symbol(t.tsym.getSimpleName().toString());
            List<Type> params = t.getTypeArguments();
            List<IExpr> args = new LinkedList<IExpr>();
            args.add(javaTypeSymbol(t));
            for (Type tt: params) {
                args.add(jmlTypeSymbol(tt));
            }
            return F.fcn(F.symbol("_JMLT_"+params.size()), args);
        }
        if (t.getTag() == TypeTag.BOT) t = syms.objectType;
        if (t.getTag() == TypeTag.ARRAY) {
            Type comptype = ((Type.ArrayType)t).getComponentType();
            IExpr e = jmlTypeSymbol(comptype);
            return F.fcn(MAKEJMLARRAYsym,e);
        }
        if (jmltypes.isArray(t)) { // JML arraylike built-in types
            Type comptype = jmltypes.elemtype(t);
            IExpr e = jmlTypeSymbol(comptype);
            return F.fcn(MAKEJMLARRAYsym,e);
        }
        if (t.getTag() == TypeTag.TYPEVAR) {
            String s = typeString(t);
            if (t instanceof Type.CapturedType) {
                if (s.startsWith("<")) {
                    s = "WILD" + (++wildcardCount);
                } else if (s.contains("#")) {
                    int k = s.indexOf(" ");
                    s = s.substring(0, k).replace("#","");
                } else {
                    log.error("jml.internal", "Unknown kind of type symbol: " + t.getClass() + " " + t.toString());
                }
            }
            s = "JMLTV_" + s;
            return F.symbol(s);
        } else if (t instanceof Type.WildcardType) {
            String s = t.toString();
            // Note - t might have a bound - FIXME - what do we do with it?
            if (s.startsWith("?")) s = "WILD" + (++wildcardCount);
            s = "JMLTV_" + s;
            return F.symbol(s);

        } else if (!t.tsym.type.isParameterized()) {
            if (t instanceof Type.WildcardType || t instanceof Type.CapturedType) {
                String s = "JMLTV_" + "WILD" + (++wildcardCount);
                ISymbol sym = F.symbol(s);
                return sym;
            } else {
                String s = "JMLT_" + typeString(t);
                return F.symbol(s);
            }
        } else if (t.getTypeArguments().isEmpty()) {
            // A generic type is being used without any type arguments. We insert new wild card variables.
            List<Type> params = t.getTypeArguments();
            List<IExpr> args = new LinkedList<IExpr>();
            args.add(javaTypeSymbol(t));
            for (Type tt: params) {
                String s = "JMLTV_" + "WILD" + (++wildcardCount);
                args.add(F.symbol(s));
            }
            return F.fcn(F.symbol("_JMLT_"+params.size()), args);
        } else {
            List<Type> params = t.getTypeArguments();
            List<IExpr> args = new LinkedList<IExpr>();
            args.add(javaTypeSymbol(t));
            for (Type tt: params) {
                args.add(jmlTypeSymbol(tt));
            }
            return F.fcn(F.symbol("_JMLT_"+params.size()), args);
        }
    }
    
    /** Records a new sort */
    public void addSort(Type t) {
        if (t.toString().equals("\\range")) return; // FIXME - why do we have to avoid a duplicate here
        t = t.stripMetadata();
        Integer oldValue = newSorts.get(t);
        if (oldValue != null) return; // already defined
        int nargs = t.isParameterized() ? t.getTypeArguments().size() : 0;
        newSorts.put(t, nargs);
    }
    
    /** The name under which a type is recorded in javaTypeSymbols */
    // A type variable is keyed apart from a class of the same name (e.g. class E vs. E of Collection<E>)
    static String typeKey(Type t) {
        return t.getTag() == TypeTag.TYPEVAR ? "JMLTV_" + t.tsym : className(t.tsym);
    }

    /** Records a type as defined. */
    public void addType(Type t) {
        t = t.stripMetadata();
        // FIXME - what if t is the type of an explicit null?
        if (t instanceof ArrayType) {
            t = ((ArrayType)t).getComponentType();
            addType(t);
        } else if (t instanceof Type.IntersectionClassType) {
            Type.IntersectionClassType it = (Type.IntersectionClassType)t;
            addType(it.supertype_field);
            for (Type itt: it.interfaces_field) addType(itt);
        } else {
            if (javaTypeSymbols.add(typeKey(t))) {
                javaTypes.add(t);
                // The sealed-type axiom refers to the permitted subtypes (#1259)
                List<Type> permitted = permittedTypes(t);
                if (permitted != null) for (Type p: permitted) addType(p);
                // We must record the bounds, but with caution since it can cause infinite recursion, in cases such as class Test<K extends Comparable<K>, O>
                if (t.getTag()  == TypeTag.TYPEVAR && !(t instanceof Type.WildcardType)) {
                    addType( ((Type.TypeVar)t).getUpperBound() );
                }
            }
            if (t.tsym.type.isParameterized()) { // true if is or should be parameterized
                if (t.getTypeArguments().size() != 0) {
                    boolean ok = true;
                    for (Type ti: t.getTypeArguments()) {
                        if (ti.getTag() == TypeTag.TYPEVAR) ok = false; 
                        if (ti.getTag() == TypeTag.WILDCARD) ok = false; 
                        addType(ti);
                    }
                    if (ok) {
                        // Caution: t.toString() may contain annotation names
                        javaParameterizedTypes.put(t.toString(),jmlTypeSymbol(t));  // FIXME - only when fully a constant and fully parameterized?
                    }
                } else {
                    if (javaTypeSymbols.add(typeKey(t))) {
                        javaTypes.add(t);
                    }
                    // This is an unparameterized use of a should-be-parameterized class symbol
//                    javaParameterizedTypes.put(t.toString(),jmlTypeSymbol(t)); // FIXME - should we make an implicit argument?
                }
//            } else if (utils.isPrimitiveType(t)) {
            } else if (jmltypes.isJmlType(t)) {
                // skip
            } else if (t.getTag() != TypeTag.TYPEVAR && t.getTag() != TypeTag.WILDCARD) {
                //IExpr tt = F.fcn(F.symbol("_JMLT_0"),javaTypeSymbol(t));
                javaParameterizedTypes.put(t.toString(),jmlTypeSymbol(t));  // FIXME - only when fully a constant?
            }
        }
//        if (t.getTag() == TypeTag.TYPEVAR && !(t instanceof Type.WildcardType)) {
//            addType( ((Type.TypeVar)t).getUpperBound() );
//        }
    }
    
    /** The erased permitted direct subtypes of t, if t is a sealed class or interface whose permitted subtypes
     * can all be loaded; otherwise null (#1259). An enum with constant bodies is implicitly sealed, permitting
     * the classes of those bodies (#1264); the list is empty if the enum is not attributed. */
    protected List<Type> permittedTypes(Type t) {
        if (!(t.tsym instanceof Symbol.ClassSymbol cs) || t.getTag() != TypeTag.CLASS) return null;
        try {
            if ((cs.flags() & Flags.SEALED) == 0 || cs.permitted.isEmpty()) return null;
            List<Type> list = new ArrayList<>();
            for (Symbol p: cs.permitted) {
                p.complete();
                list.add(p.erasure(jmltypes));
            }
            return list;
        } catch (Symbol.CompletionFailure e) {
            return null;
        }
    }

    Map<String,Integer> typeFamilies = new HashMap<>();
    public void addTypeFamily(Type t, int n) {
        String name = t.tsym.toString();
        if (!typeFamilies.keySet().contains(name)) {
            typeFamilies.put(name,n);
        }
    }
    
    /** Converts a BasicBlock into SMTLIB, adding commands into the
     * current 'commands' list.
     */
    public void convertBasicBlock(BasicProgram.BasicBlock block) {
        ListIterator<JCStatement> iter = block.statements.listIterator();
        IExpr tail; 
        if (block.followers.isEmpty()) {
            tail = F.symbol("true");
        } else if (block.followers.size() == 1) {
            tail = F.symbol(block.followers.get(0).id.name.toString());
        } else {
            ArrayList<IExpr> args = new ArrayList<IExpr>();
            for (BasicProgram.BasicBlock bb: block.followers) {
                args.add(F.symbol(bb.id.name.toString()));
            }
            tail = F.fcn(andSym,args);
        }
        
        // First add all declarations
        while (iter.hasNext()) {
            convertDeclaration(iter.next());
        }

        // Then construct the block expression from the end to the start
        
        tail = convertList2(block.id.toString(),block.statements,tail);

        LinkedList<IExpr> args = new LinkedList<IExpr>();
        args.add(F.symbol(block.id.toString()));
        args.add(tail);
        tail = F.fcn(eqSym,args);
        commands.add(new C_assert(tail));

    }
    
    public static class ScanQuant extends JmlTreeScanner {
        boolean hasQuant;
        public boolean check(JCExpression e) { hasQuant = false; scan(e); return hasQuant; }
        @Override
        public void visitJmlQuantifiedExpr(JmlQuantifiedExpr e) { hasQuant = true; }
    };

    
    public boolean containsQuant(JCExpression e) {
        if (e instanceof JmlQuantifiedExpr) return true;
        var scan = new ScanQuant();
        return scan.check(e);
    }
    
    // FIXME - things ought to work equivalently with this variable flase
    public static boolean useFcnDef = true;
    
    /** If the statement is a variable declaration, converts it to an SMT
     * declare-fun or define-fun of the appropriate sort, depending on whether
     * there is an initializer or not.
     * @param stat
     */
    public void convertDeclaration(JCStatement stat) {
        if (stat instanceof JmlVariableDecl decl) {
            boolean outer = useBV;
            if (mixed) useBV = classifier.isBV(decl);
            try {
                // convert to a declaration or definition
                IExpr init = null;
                if (useFcnDef) init = decl.init == null ? null : convertExpr(decl.init);
                
                String s = makeBarEnclosedString(decl.name.toString());
                ISymbol sym = F.symbol(s);
                if (!utils.isJavaOrJmlPrimitiveOrVoidType(decl.type)) addType(decl.type);
                ISort sort = convertSort(decl.type);
                if (init == null) {
                    commands.add(new C_declare_fun(
                            sym,
                            emptyList,
                            sort));
                } else if (containsQuant(decl.init)) {
                    // When determining model values of a failed proof, SMT (or at least Z3) objects to 
                    // asking for values of variables that have been defined by a define-fun where the
                    // initialization expression contains a quantified expression. It works OK to 
                    // declare the variable and assert it is equal to its initializer
                    commands.add(new C_declare_fun(
                            sym,
                            emptyList,
                            sort));
                    commands.add(new C_assert(
                            F.fcn(eqSym, sym, init)
                            ));
                } else {
                    commands.add(new C_define_fun(
                            sym,
                            new LinkedList<IDeclaration>(),
                            sort,
                            init));
                }
                // An identifier may be appended to a JmlVariableDecl simply
                // to have an expression with which to associated an SMT value
                if (decl.ident != null) bimap.put(decl.ident, sym);
//                if (sort == refSort && (decl.type instanceof Type.ClassType)) {
//                    ICommand c = new C_assert(
//                            F.fcn(orSym,F.fcn(eqSym, sym, nullSym),makeInstanceof(sym,decl.type))
//                            );
//                   commands.add(c);
//                }
            } catch (JmlBVException ee) {
                throw ee;
            } catch (RuntimeException ee) {
                // skip - error already issued // FIXME - better recovery
            } finally {
                useBV = outer;
            }
        }
    }
    
    // Given a list of statements, as in a block, we need to translate them in forward order, but then
    // concatenate them into an expression in reverse order. Rather then using a potentially very deep call stack
    // (which was observed to lead to an overflowing stack) we translate the expressions, push them onto a stack,
    // and then pop them off the stack, assembling them into the overall block expression.
    public IExpr convertList2(String blockid, List<JCStatement> list, IExpr tail) {
        ListIterator<JCStatement> iter = list.listIterator();
        Stack<IExpr> stack = new Stack<IExpr>();
        int count = 0;
        
        while (iter.hasNext()) {
            JCStatement stat = iter.next();
            try {
                if (stat instanceof JmlVariableDecl) {
                    JmlVariableDecl decl = (JmlVariableDecl)stat;
                    if (!useFcnDef && decl.init != null) {
                        IExpr exx = mixed ? convertExprAs(decl.init, classifier.isBV(decl)) : convertExpr(decl.init);
                        exx = F.fcn(F.symbol("="), F.symbol(decl.name.toString()), exx);
                        ISymbol newsym = F.symbol(blockid + "__A" + (++count));
                        commands.add(new C_define_fun(newsym,new LinkedList<IDeclaration>(),boolSort,exx));
                        stack.push(newsym);
                    }
                    continue;
                } else if (stat instanceof JmlStatementExpr) {
                    JmlStatementExpr s = (JmlStatementExpr)stat;
                    if (s.clauseType == assumeClause) {
                        if (s.label == Label.METHOD_DEFINITION) {
                            JCExpression ex = s.expression;
                            ex = ((JmlQuantifiedExpr)ex).value;
                            JCExpression lhs = ((JCTree.JCBinary)ex).lhs;
                            JCTree.JCMethodInvocation mcall = (JCTree.JCMethodInvocation)lhs;
                            JCExpression nm = mcall.meth;
                            JCExpression rhs = ((JCTree.JCBinary)ex).rhs;
                            addFunctionDefinition(nm.toString(),mcall.args,rhs);
                        } else if (s.label == Label.ASSIGNMENT && (s.expression instanceof JCBinary bin)) {
                            // This is an assumption that lhs == rhs because of an assignment.
                            // It is translated as an identiity equality
                            boolean bv = mixed ? classifier.isBV(bin) : useBV;
                            var lhs = convertExprAs(bin.lhs, bv);
                            var rhs = convertExprAs(bin.rhs, bv);
                            IExpr exx = F.fcn(eqSym, lhs, rhs);
                            ISymbol newsym = F.symbol(blockid + "__A" + (++count));
                            commands.add(new C_define_fun(newsym,new LinkedList<IDeclaration>(),boolSort,exx));
                            stack.push(newsym);
                        } else {
                            // This is an assumption of an arbitrary expression. It is a binary equality it
                            // may be translated to use an equality comparison appropriate to the types of the arguments.
                            // For example |`range:eq| for \range arguments.
                            IExpr exx = convertExpr(s.expression);
                            ISymbol newsym = F.symbol(blockid + "__A" + (++count));
                            commands.add(new C_define_fun(newsym,new LinkedList<IDeclaration>(),boolSort,exx));
                            stack.push(newsym);
                        }
                    } else if (s.clauseType == assertClause) {
                        IExpr exx = convertExpr(s.expression);
                        stack.push(exx);
                    } else if (s.clauseType == checkClause) {
                        IExpr exx = convertExpr(s.expression);
                        stack.push(exx);
                    } else if (s.clauseType == commentClause) {
                        if (s.id == null || !s.id.startsWith("ACHECK")) continue;
                        int k = s.id.indexOf(" ");
                        k = Integer.valueOf(s.id.substring(k+1));
                        s.optionalExpression = k != assumeCount ? null : (treeutils.falseLit);;
                        if (k != assumeCount) continue;
                        IExpr exx = convertExpr(treeutils.falseLit);
                        stack.push(exx);
                    } else {
                        log.error("jml.internal", "Incorrect kind of token encountered when converting a BasicProgram to SMTLIB: " + s.clauseType.keyword());
                        break;
                    }
                } else {
                    log.error("jml.internal", "Incorrect kind of statement encountered when converting a BasicProgram to SMTLIB: " + stat.getClass());
                    break;
                }
            } catch (JmlBVException ee) {
                throw ee;
            } catch (RuntimeException ee) {
                // There is no recovery from this
                log.error("jml.internal", "Exception while translating block: " + ee);
                ee.printStackTrace();
                break;
            }
        }
        int n = 0;
        while (iter.hasPrevious()) {
            JCStatement stat = iter.previous();
            try {
                if (stat instanceof JmlVariableDecl) {
                    continue;
                } else if (stat instanceof JmlStatementExpr) {
                    JmlStatementExpr s = (JmlStatementExpr)stat;
                    if (s.clauseType == assumeClause) {
                        if (s.label == Label.METHOD_DEFINITION) {
                            // skip
                        } else {
                            IExpr exx = stack.pop();
                            tail = F.fcn(impliesSym, exx, tail);
                            ++n;
                        }
                    } else if (s.clauseType == assertClause) {
                        IExpr exx = stack.pop();
                        // The first return is the classic translation; the second
                        // effectively inserts an assume after an assert. I'm not
                        // sure it makes any difference. TODO - evaluate this sometime.
                        //return F.fcn(andSym, exx, tail);
                        tail = F.fcn(andSym, exx, F.fcn(impliesSym, exx, tail));
                        ++n;
                    } else if (s.clauseType == checkClause) {
                        IExpr exx = stack.pop();
                        // The first return is the classic translation; the second
                        // effectively inserts an assume after an assert. I'm not
                        // sure it makes any difference. TODO - evaluate this sometime.
                        //return F.fcn(andSym, exx, tail);
                        tail = F.fcn(andSym, exx, F.fcn(impliesSym, exx, tail));
                        ++n;
                    } else if (s.clauseType == commentClause) {
                        if (s.id == null || !s.id.startsWith("ACHECK")) continue;
                        int k = s.id.indexOf(" ");
                        k = Integer.valueOf(s.id.substring(k+1));
                        if (k != assumeCount) continue;
                        IExpr exx = stack.pop();
                        tail = exx;
                    } else {
                        log.error("jml.internal", "Incorrect kind of token encountered when converting a BasicProgram to SMTLIB: " + s.keyword);
                        break;
                    }
                    if (n > 250) { // 250 is chosen just to make sure there is not a stack overflow if there is a huge basic block
                        ISymbol nm = F.symbol("|##PTMP_" + (++ptmp)+ "##|");  // Just something that will not be encountered elsewhere
                        C_define_fun c = new C_define_fun(nm, new LinkedList<IDeclaration>(), boolSort, tail);
                        commands.add(c);
                        tail = nm;
                        n = 0;

                    }
                } else {
                    log.error("jml.internal", "Incorrect kind of statement encountered when converting a BasicProgram to SMTLIB: " + stat.getClass());
                    break;
                }
            } catch (RuntimeException ee) {
                // skip - error already issued // FIXME - better recovery
                break;
            }
        }
        return tail;
    }
    
    int ptmp = 0;

    
    // FIXME - review this - need to choose between java and jml - may depend on the artihmetic mode
    /** Converts a Java/JML type into an SMT Sort */
    public ISort convertSort(Type t) {
        if ( t == null) {
            log.error("jml.internal", "No type translation implemented when converting a BasicProgram to SMTLIB: " + t);
            Utils.dumpStack();
            throw new RuntimeException();
        }
        TypeTag tag = t.getTag();
        if (jmltypes.isJmlType(t)) {
        	String ts = t.tsym.toString();
            if (t.tsym == JmlPrimitiveTypes.stringTypeKind.getSymbol(context)) {
                return stringSort;
            } else if (t.tsym == BIGINT) {
                return useBV ? bv32Sort : intSort;
            } else if (t.tsym == REAL) { // FIXME - settle on which
                addReal();
                return realSort;
            } else if (t.tsym == TYPE) {
                return jmlTypeSort;
            } else if (ts.startsWith("org.jmlspecs.lang.internal.map") || ts.startsWith("\\map")) {
                Type t1 = t.getTypeArguments().head;
                Type t2 = t.getTypeArguments().tail.head;
                ISort s1 = convertSort(t1);
                ISort s2 = convertSort(t2);
                return F.createSortExpression(arraySym, s1, s2);
            } else if (ts.startsWith("org.jmlspecs.lang.internal.set") || ts.startsWith("\\set")) {
                Type t1 = t.getTypeArguments().head;
                ISort s1 = convertSort(t1);
                return F.createSortExpression(arraySym, s1, boolSort);
            } else if (ts.startsWith("org.jmlspecs.lang.internal.array") || ts.startsWith("\\array")) {
                Type t1 = t.getTypeArguments().head;
                ISort s1 = convertSort(t1);
                return F.createSortExpression(arraySym, intSort, s1);
            } else if (ts.startsWith("org.jmlspecs.lang.internal.seq") || ts.startsWith("\\seq")) {
                Type t1 = t.getTypeArguments().head;
                if (t1 == null) log.error("jml.internal", "No type argument supplied to " + ts);
                ISort s1 = convertSort(t1);
                var sort = F.createSortExpression(seqSym, s1);
                //System.out.println("CONVERTING " + ts + " TO " + sort);
                return sort;
            } else if (ts.startsWith("org.jmlspecs.lang.internal.set") || ts.startsWith("\\set")) {
                Type t1 = t.getTypeArguments().head;
                ISort s1 = convertSort(t1);
                var sort = F.createSortExpression(setSym, s1);
                //System.out.println("CONVERTING " + ts + " TO " + sort);
                return sort;
//            } else if (ts.startsWith("org.jmlspecs.lang.internal.map") || ts.startsWith("\\map")) {
//                Type t1 = t.getTypeArguments().head;
//                ISort s1 = convertSort(t1);
//                var sort = F.createSortExpression(mapSym, s1);
//                //System.out.println("CONVERTING " + ts + " TO " + sort);
//                return sort;
            } else if (ts.startsWith("org.jmlspecs.lang.internal.array") || ts.startsWith("\\array")) {
                Type t1 = t.getTypeArguments().head;
                ISort s1 = convertSort(t1);
                var sort = F.createSortExpression(ARRAYSym, s1);
                //System.out.println("CONVERTING " + ts + " TO " + sort);
                return sort;
            } else if (ts.startsWith("org.jmlspecs.lang.internal.intmap") || ts.equals("\\intmap")) {
                Type t1 = t.getTypeArguments().head;
                ISort s1 = convertSort(t1);
                return F.createSortExpression(arraySym, intSort, s1);
            } else if (ts.equals("org.jmlspecs.lang.internal.intset") || ts.equals("\\intset")) {
                return intsetSort;
            } else if (t.tsym == JmlPrimitiveTypes.rangeTypeKind.getSymbol(context)) {
                return rangeSort;
            } else if (t.isParameterized()) {
                List<ISort> args = new LinkedList<ISort>();
                t.getTypeArguments().forEach(tt -> args.add(convertSort(tt)));
                addType(t);
                var sort = F.createSortExpression((ISymbol)javaTypeSymbol(t), args);
                //System.out.println("CONVERTING " + ts + " TO " + sort);
                return sort;
            } else {
                addSort(t);
                var sort = sortSymbol(t);
                return sort;
        	}
        } else if (tag == TypeTag.NONE || tag == TypeTag.UNKNOWN){
            return refSort; // FIXME - just something

        } else if (t instanceof BasicBlocker2.Array2Type) {
            return refSort;
        } else if (jmltypes.isArray(t) && !(t instanceof Type.ArrayType)) {
            return refSort;

        } else if (tag == TypeTag.CLASS && utils.isJavaOrJmlPrimitiveType(t) && !t.isParameterized()) {
            if (false && t.isParameterized()) {
                List<Type> targs = t.tsym.type.getTypeArguments();
                Iterator<Type> iter = targs.iterator();
                List<ISort> sorts = new LinkedList<>();
                while (iter.hasNext()) {
                    Type tt = iter.next();
                    ISort s = convertSort(tt);
                    sorts.add(s);
                }
                addTypeFamily(t,targs.size());
                ISymbol sss = (ISymbol)jmlTypeSymbol(t);
                return F.createSortExpression( sss, sorts);
            } else {
                Utils.debugOut().println("ADDING TYPE " + t);
                addType(t);
//                return F.createSortExpression((ISymbol)jmlTypeSymbol(t));
                return F.createSortExpression((ISymbol)javaTypeSymbol(t));            }
        } else {
            if (tag == TypeTag.BOOLEAN) {
                return F.Bool();
            } else if (tag == TypeTag.INT) { 
                return useBV ? bv32Sort : intSort;
            } else if (tag == syms.objectType.getTag()) {
                return refSort;
            } else if (tag == TypeTag.SHORT) { 
                return useBV ? bv16Sort : intSort;
            } else if (tag == TypeTag.CHAR) { 
                return useBV ? bv16Sort : intSort;
            } else if (tag == TypeTag.BYTE) { 
                return useBV ? bv8Sort : intSort;
            } else if (tag == TypeTag.LONG) { 
                return useBV ? bv64Sort : intSort;
            } else if (tag == TypeTag.FLOAT) { 
                if (useFP) return float32Sort;
                return fpr.sort();
            } else if (tag == TypeTag.DOUBLE) { 
                if (useFP) return float64Sort;
                return fpr.sort();
            } else if (tag == TypeTag.ARRAY) {
                return refSort;
//                ArrayType at = (ArrayType)t;
//                return F.createSortExpression(F.symbol("Array"),refSort,F.createSortExpression(F.symbol("Array"),refSort,convertSort(at.elemtype)));
            } else if (tag == TypeTag.BOT) {
                return refSort;
            } else if (t instanceof Type.TypeVar) {
                return refSort;
            } else {
                // FIXME - what gets here?
                return F.createSortExpression((ISymbol)javaTypeSymbol(t)); // FIXME - use the common method for translating to type names?
                //            log.error("jml.internal", "No type translation implemented when converting a BasicProgram to SMTLIB: " + t);
                //            throw new RuntimeException();
            }
        }
    }
    
    /** Converts an AST expression into SMT form. */
    public IExpr convertExpr(JCExpression expr) {
        if (!mixed || expr == null || expr instanceof JCLiteral) {
            // Under --esc-bv=mixed a literal is written in the representation of its context
            scan(expr);
            return result;
        }
        boolean outer = useBV;
        boolean mine = classifier.isBV(expr);
        useBV = mine;
        try {
            scan(expr);
        } finally {
            useBV = outer;
        }
        if (mine != outer && result != null && isJavaIntegral(expr.type) && !isFieldHeap(expr)) {
            TypeTag tag = expr.type.getTag();
            result = mine ? bvToInt(tag, result) : intToBV(bits(tag), result);
        }
        return result;
    }

    /** Translates expr as a value of the given representation (bit-vector or Int), under --esc-bv=mixed */
    protected IExpr convertExprAs(JCExpression expr, boolean bv) {
        boolean outer = useBV;
        useBV = bv;
        try {
            return convertExpr(expr);
        } finally {
            useBV = outer;
        }
    }

    public List<IExpr> convertExprList(List<JCExpression> list) {
        List<IExpr> newargs = new LinkedList<IExpr>();
        for (JCExpression e: list) {
            newargs.add(convertExpr(e));
        }
        return newargs;
    }
    
    // We need to be able to translate expressions
    
    /** Issues a error message about the AST node not being implemented */
    public void notImpl(JCTree tree) {
    	utils.error(tree, "esc.not.implemented","Not yet supported expression node in converting BasicPrograms to SMTLIB: " + tree.getClass());
    }
    
    /** Issues an error message about something not being implemented */
    public void notImpl(DiagnosticPosition pos, String msg) {
    	utils.error(pos, "esc.not.implemented","Not yet supported feature in converting BasicPrograms to SMTLIB: " + msg);
    }
    
    public static class JmlBVException extends RuntimeException {
		private static final long serialVersionUID = 1L;
    }
    
    /** Issues an error message about bit-vector operations */
    public void notImplBV(DiagnosticPosition pos, String msg) {
        if (mixed) utils.error(pos, "jml.internal", "A bit-vector operation outside a bit-vector group under --esc-bv=mixed (#1391) [" + msg + "]");
        else utils.error(pos, "jml.message","This method uses bit-vector operations and must be run with --esc-bv=mixed or true [" + msg + "]");
        throw new JmlBVException();
    }
    
    /** Reports that quantified expression 'that' is not supported, and returns a new constant for its value */
    protected IExpr unsupportedQuantifier(JmlQuantifiedExpr that) {
        notImplWarn(that, "JML Quantified expression using " + that.kind.keyword());
        ISymbol sym = F.symbol(makeBarEnclosedString(that));
        addConstant(sym,convertSort(that.type),null);
        return sym;
    }

    /** Translates (\\sum T x; R; V), (\\product T x; R; V) or (\\num_of T x; R; V) -- given the
     * translations range (of R) and value (of V), the declaration of x in params, and the variables
     * bound around the expression in outerScope -- into a call of a recursive function
     * <pre>
     *   (define-fun-rec f ((lo Int) (x Int) outer...) S
     *      (ite (&lt; x lo) base (op (f lo (- x 1) outer...) (ite R V base))))
     * </pre>
     * applied to (lo, hi, outer...), where op is + (or * for \\product), base is 0 (or 1), and lo
     * and hi are the greatest lower and least upper bound on x among the comparisons in R (see
     * IntegerRangeBounds); \\num_of is the \\sum of 1 over R && V. The solver uses the definition
     * by unfolding it, not by induction: for a range of known size it in effect computes the
     * result, and for a symbolic range it can relate f(lo, k) to f(lo, k-1). The recursion is on
     * the upper end so that one unfolding gives the step a loop that accumulates over increasing
     * x needs, e.g. (\\sum 0 <= j < k+1) == (\\sum 0 <= j < k) + a[k]. Since R is re-checked for each
     * x, R may have conjuncts other than its bounds. Returns null, for the caller to report the
     * expression as not supported, if x is not a single integral variable, if R does not bound x
     * on both sides, if the result is not an integer, or in bit-vector mode. Based on PR #773 by the
     * OpenJML Senior Design group. */
    protected /*@ nullable */ IExpr recursiveQuantifier(JmlQuantifiedExpr that, IExpr range, IExpr value,
            List<IDeclaration> params, List<IDeclaration> outerScope) {
        if (useBV || params.size() != 1 || params.get(0).sort() != intSort) return null;
        ISort resultSort = convertSort(that.type);
        if (resultSort != intSort) return null;
        IntegerRangeBounds bounds = IntegerRangeBounds.of(that.decls.head.sym, that.range);
        IDeclaration x = params.get(0);
        // The range of x's type is conjoined to every range (JmlAssertionAdder); its bounds are not
        // bounds the function can recur over (2^32 or more steps), so they do not count toward lo
        // and hi, but are kept as a guard on each term
        IExpr guard = null;
        for (var list: java.util.List.of(bounds.lower, bounds.upper)) {
            for (var b: list) {
                if (!IntegerRangeBounds.isTypeExtreme(b.expr())) continue;
                IExpr e = convertExpr(b.expr());
                IExpr c = list == bounds.lower ? F.fcn(F.symbol(b.strict() ? "<" : "<="), e, x.parameter())
                                               : F.fcn(F.symbol(b.strict() ? "<" : "<="), x.parameter(), e);
                guard = guard == null ? c : F.fcn(andSym, guard, c);
            }
        }
        bounds.lower.removeIf(b -> IntegerRangeBounds.isTypeExtreme(b.expr()));
        bounds.upper.removeIf(b -> IntegerRangeBounds.isTypeExtreme(b.expr()));
        if (bounds.lower.isEmpty() || bounds.upper.isEmpty()) return null;
        // lo is the greatest lower bound, hi the least upper bound; a strict bound is moved by one
        IExpr lo = null, hi = null;
        for (var b: bounds.lower) {
            IExpr e = convertExpr(b.expr());
            if (b.strict()) e = F.fcn(F.symbol("+"), e, F.numeral(1));
            lo = lo == null ? e : F.fcn(iteSym, F.fcn(F.symbol(">="), lo, e), lo, e);
        }
        for (var b: bounds.upper) {
            IExpr e = convertExpr(b.expr());
            if (b.strict()) e = F.fcn(F.symbol("-"), e, F.numeral(1));
            hi = hi == null ? e : F.fcn(iteSym, F.fcn(F.symbol("<="), hi, e), hi, e);
        }
        String kind = that.kind.keyword();
        boolean isProduct = kind.equals(QuantifiedExpressions.qproductID);
        IExpr base = F.numeral(isProduct ? 1 : 0);
        // When R consists only of the bounds, lo <= x <= hi implies it, and the term need not test it
        // (beyond the guard); then the function does not mention the variables in the bounds (such
        // as a loop's \\count), and occurrences that differ only in their bounds share it
        IExpr test = bounds.exact ? guard : range;
        if (kind.equals(QuantifiedExpressions.qnumofID)) {
            test = test == null ? value : F.fcn(andSym, test, value);
            value = F.numeral(1);
        }
        IExpr term = test == null ? value : F.fcn(iteSym, test, value, base);
        ISymbol loSym = F.symbol("|#lo#|");
        List<IDeclaration> fparams = new LinkedList<>();
        fparams.add(F.declaration(loSym, intSort));
        fparams.add(x);
        fparams.addAll(outerScope);
        List<IExpr> recursiveArgs = new LinkedList<>();
        recursiveArgs.add(loSym);
        recursiveArgs.add(F.fcn(F.symbol("-"), x.parameter(), F.numeral(1)));
        for (IDeclaration d: outerScope) recursiveArgs.add(d.parameter());
        java.util.function.Function<ISymbol,IExpr> bodyOf = f -> F.fcn(iteSym, F.fcn(F.symbol("<"), x.parameter(), loSym), base,
                F.fcn(F.symbol(isProduct ? "*" : "+"), F.fcn(f, recursiveArgs), term));
        // Occurrences with the same definition (up to the name of x) share one function, so that the
        // solver can equate, e.g., a loop invariant's \\sum with a postcondition's
        String xname = java.util.regex.Pattern.quote(x.parameter().toString());
        String key = (kind + " " + fparams + " " + bodyOf.apply(F.symbol("|#f#|")))
                .replaceAll("(?<=[\\s(])" + xname + "(?=[\\s)])", "|#x#|");
        ISymbol f = recursiveFunctions.get(key);
        if (f == null) {
            f = F.symbol("|#" + kind.substring(1) + "_" + (++recursiveQuantifierCount) + "#|");
            recursiveFunctions.put(key, f);
            commands.add(new C_define_fun_rec(f, fparams, resultSort, bodyOf.apply(f)));
        }
        List<IExpr> args = new LinkedList<>();
        args.add(lo);
        args.add(hi);
        for (IDeclaration d: outerScope) args.add(d.parameter());
        return F.fcn(f, args);
    }

    /** Whether e is an integer numeral, possibly negated */
    static boolean isNumeral(IExpr e) {
        if (e instanceof IExpr.INumeral) return true;
        return e instanceof IExpr.IFcnExpr f && f.head().toString().equals("-") && f.args().size() == 1
                && f.args().get(0) instanceof IExpr.INumeral;
    }

    /** Java integer division (name == cdivq) or remainder (name == cmodq) of args, for use inside the
     * body of a quantifier without explicit triggers (with explicit triggers, the solver infers none). |#cdiv#| is a define-fun, which the solver expands in place, and % is
     * translated directly into arithmetic, so neither leaves a term that the solver can use as a
     * trigger: a quantifier such as (\forall int c; c > 0 && a % c == 0 ...) then has only
     * arithmetic triggers, such as (* -1 c), which can loop (issue #997). These are declared
     * (uninterpreted) functions instead, each defined by an axiom whose only trigger is an
     * application of the function itself, so the axiom creates no new triggering terms. The
     * declarations are added to the script only when used. */
    protected IExpr quantDivMod(String name, List<IExpr> args) {
        String div = "(ite (>= a 0) (div a b) (div (- a) (- b)))";
        if (name.equals(cdivq)) {
            if (!cdivqDeclared) {
                cdivqDeclared = true;
                startCommands.add(command(smt, "(declare-fun " + cdivq + " (Int Int) Int)"));
                startCommands.add(command(smt, "(assert (forall ((a Int) (b Int)) (! (= (" + cdivq + " a b) " + div + ") :pattern ((" + cdivq + " a b)))))"));
            }
        } else {
            if (!cmodqDeclared) {
                cmodqDeclared = true;
                startCommands.add(command(smt, "(declare-fun " + cmodq + " (Int Int) Int)"));
                startCommands.add(command(smt, "(assert (forall ((a Int) (b Int)) (! (= (" + cmodq + " a b) (- a (* b " + div + "))) :pattern ((" + cmodq + " a b)))))"));
            }
        }
        return F.fcn(F.symbol(name), args);
    }

    /** Declares LOCKLT, an uninterpreted strict partial order on references (#117) */
    protected void declareLockOrder() {
        if (lockOrderDeclared) return;
        lockOrderDeclared = true;
        String lt = LOCKLT;
        startCommands.add(command(smt, "(declare-fun " + lt + " (REF REF) Bool)"));
        startCommands.add(command(smt, "(assert (forall ((a REF)) (! (not (" + lt + " a a)) :pattern ((" + lt + " a a)))))"));
        startCommands.add(command(smt, "(assert (forall ((a REF) (b REF) (c REF)) (! (=> (and (" + lt + " a b) (" + lt + " b c)) (" + lt
                + " a c)) :pattern ((" + lt + " a b) (" + lt + " b c)))))"));
    }

    /** A quantifier body that uses cdivq or cmodq can be instantiated only from ground cdivq or cmodq
     * terms, but / and % outside quantifiers are translated directly (for instance n % 2, needed to
     * instantiate (\\forall int k; 2 <= k < n; n % k != 0) with k == 2). So when the script uses
     * cdivq (cmodq), each ground / (%) term is asserted equal to its cdivq (cmodq) form. Terms that
     * mention variables bound by a let, a quantifier or a function definition are not ground and are skipped. */
    protected void linkGroundDivMods() {
        if (!cdivqDeclared && !cmodqDeclared) return;
        Set<String> done = new HashSet<>();
        for (GroundDivMod g: groundDivMods) {
            if (!(g.name().equals(cdivq) ? cdivqDeclared : cmodqDeclared)) continue;
            if (g.args().stream().anyMatch(this::mentionsBound)) continue;
            IExpr q = F.fcn(F.symbol(g.name()), g.args());
            if (done.add(q.toString())) commands.add(new C_assert(F.fcn(eqSym, q, g.value())));
        }
    }

    /** Whether e might mention a bound variable (see boundNames); anything but symbols, literals and
     * function applications is assumed to */
    protected boolean mentionsBound(IExpr e) {
        if (e instanceof IExpr.ISymbol sym) return boundNames.contains(sym.toString());
        if (e instanceof IExpr.ILiteral) return false;
        if (e instanceof IExpr.IFcnExpr f) return f.args().stream().anyMatch(this::mentionsBound);
        return true;
    }

    /** Issues an error message about something not being implemented */
    public void notImplWarn(DiagnosticPosition pos, String msg) {
    	utils.warning(pos, "esc.not.implemented","Not yet supported feature in converting BasicPrograms to SMTLIB: " + msg);
    }
    
    /** Issues an error message that a particular AST node should not be being used in the input basic block program */
    public void shouldNotBeCalled(JCTree tree) {
    	utils.error(tree, "jml.internal","This node should not be present in converting BasicPrograms to SMTLIB: " + tree.getClass() + " " + tree.toString());
    }
    
    /** A set to hold the names of implicit functions that have been defined so far
     * (so we don't duplicate definitions).
     */
    protected Set<String> fcnsDefined = new HashSet<String>();
    
    protected void recordFcn(String newname) {
        String bnewname = makeBarEnclosedString(newname);
        fcnsDefined.add(bnewname);
    }
    
    /** Adds a function with the given name and a definition if it is not already added. */
    protected void addFcn(String newname, JCMethodInvocation tree) {
        //System.out.println("ADDING FCN " + newname + " " + tree + " " + tree.type + " " + tree.meth.type + " " + TreeInfo.symbolFor(tree.meth));
        String bnewname = makeBarEnclosedString(newname);
        if (fcnsDefined.add(bnewname)) {
            var rt = tree.type;
            if (tree.meth.type != null) rt = tree.meth.type.getReturnType();
            if (TreeInfo.symbolFor(tree.meth) != null) rt = TreeInfo.symbolFor(tree.meth).type.getReturnType();
            // Was not already present
            ISymbol n = F.symbol(bnewname);
            String fn = mixed ? fnKey(tree) : null;
            boolean outer = useBV;
            if (mixed) useBV = fn != null && classifier.isBV(fn + "#r");
            ISort resultSort = convertSort(rt);
            List<ISort> argSorts = new LinkedList<ISort>();
            // Adds an argument for the receiver, if the function is not static
            if (tree.meth instanceof JCFieldAccess && ((JCFieldAccess)tree.meth).selected != null && !((JCFieldAccess)tree.meth).sym.isStatic()) {  // FIXME _ JML sstatic?
                argSorts.add(refSort);
            }
            int ai = 0;
            for (JCExpression e: tree.args) {
                if (mixed) useBV = fn != null && classifier.isBV(fn + "#" + ai);
                argSorts.add(convertSort(e.type));
                ai++;
            }
            useBV = outer;
            C_declare_fun c = new C_declare_fun(n,argSorts,resultSort);
            commands.add(c);
        }
        
    }
    
    /** The method functions f with an axiom whose body has a quantified fact that calls f on arithmetic combining
     * two or more of the quantified variables, such as (\forall int i,j; ...; f(i).f(j) == f(i+j)). Each instance of
     * the fact combines existing calls of f into another one to match, without end, so within quantifiers such calls
     * use a limited copy of f instead (#1385). The copy equals f, by an axiom triggered on calls of f only, so these
     * instances create no new calls of f. Calls such as f(n-1) or (\forall int i; ...; f(i) == ... f(i-1)) are not
     * limited: they unfold a recursive definition, which proofs need. */
    protected final Set<Name> recursiveFcns = new HashSet<>();

    /** The variables of the quantified expressions being translated, except the formals of method axioms (see
     * recursiveFcns) */
    protected final Set<Symbol> quantifiedVars = new HashSet<>();

    /** True when translating the triggers of a quantified expression */
    boolean inTriggers = false;

    /** Fills recursiveFcns from the method axioms in the program */
    protected void findRecursiveFcns(BasicProgram program) {
        recursiveFcns.clear();
        var finder = new org.jmlspecs.openjml.visitors.JmlTreeScanner(context) {
            /** The functions whose axioms enclose the current expression, and the variables quantified within them */
            final LinkedList<Name> callees = new LinkedList<>();
            final Set<Symbol> bound = new HashSet<>();

            @Override
            public void visitJmlQuantifiedExpr(JmlQuantifiedExpr that) {
                Name callee = axiomCallee(that);
                if (callee != null) callees.add(callee);
                else for (JCVariableDecl d: that.decls) bound.add(d.sym);
                try {
                    super.visitJmlQuantifiedExpr(that);
                } finally {
                    for (JCVariableDecl d: that.decls) bound.remove(d.sym);
                    if (callee != null) callees.removeLast();
                }
            }

            @Override
            public void visitApply(JCMethodInvocation that) {
                if (that.meth instanceof JCIdent id && callees.contains(id.name) && combinesVariables(that, bound)) {
                    recursiveFcns.add(id.name);
                }
                super.visitApply(that);
            }
        };
        for (JCExpression e: program.background()) finder.scan(e);
        for (BasicProgram.Definition d: program.definitions()) finder.scan(d.value);
        for (BasicProgram.BasicBlock b: program.blocks()) finder.scan(b.statements());
    }

    /** If the expression is a method axiom, which is triggered on a call of the method's function on just the axiom's
     * variables (and perhaps a heap), the name of that function; otherwise null */
    protected static Name axiomCallee(JmlQuantifiedExpr that) {
        if (that.triggers == null || !(that.triggers.head instanceof JCMethodInvocation call) || !(call.meth instanceof JCIdent id)) return null;
        Set<Symbol> args = new HashSet<>();
        for (JCExpression a: call.args) {
            if (!(a instanceof JCIdent aid)) return null;
            args.add(aid.sym);
        }
        for (JCVariableDecl d: that.decls) if (!args.contains(d.sym)) return null;
        return id.name;
    }

    /** Whether some argument of the call is an arithmetic expression that mentions at least two of the given variables */
    protected boolean combinesVariables(JCMethodInvocation call, Set<Symbol> vars) {
        for (JCExpression arg: call.args) {
            JCExpression a = TreeInfo.skipParens(arg);
            while (a instanceof JCTypeCast c) a = TreeInfo.skipParens(c.expr);
            if (!(a instanceof JCBinary || a instanceof JCUnary) || a.type == null || !JmlTypes.instance(context).isNumeric(a.type)) continue;
            Set<Symbol> used = new HashSet<>();
            new com.sun.tools.javac.tree.TreeScanner() {
                @Override
                public void visitIdent(JCIdent id) {
                    if (vars.contains(id.sym)) used.add(id.sym);
                }
            }.scan(a);
            if (used.size() >= 2) return true;
        }
        return false;
    }

    /** Declares the limited copy of a function that is already declared, if not already done, and returns its name (see
     * recursiveFcns) */
    protected String addLimitedFcn(String name, JCMethodInvocation tree) {
        String limited = makeBarEnclosedString(name.replace("|","") + "$limited");
        if (!fcnsDefined.contains(limited)) {
            addFcn(limited, tree);
            List<IDeclaration> params = new LinkedList<>();
            List<IExpr> args = new LinkedList<>();
            for (JCExpression e: tree.args) {
                ISymbol a = F.symbol("a" + args.size());
                params.add(F.declaration(a, convertSort(e.type)));
                args.add(a);
            }
            IExpr call = F.fcn(F.symbol(name), args);
            commands.add(new C_assert(F.forall(params, F.fcn(eqSym, call, F.fcn(F.symbol(limited), args)), Arrays.asList(call))));
        }
        return limited;
    }

    protected void addFunctionDefinition(String newname, List<JCExpression> args, JCExpression expr) {
        String bnewname = makeBarEnclosedString(newname);
        if (fcnsDefined.add(bnewname)) {
            // Was not already present
            ISymbol n = F.symbol(bnewname);
            String fn = "fn:" + newname;
            boolean outer = useBV;
            if (mixed) useBV = classifier.isBV(fn + "#r");
            ISort resultSort = convertSort(expr.type);
            boolean resultBV = useBV;
            List<IDeclaration> argDecls = new LinkedList<IDeclaration>();
//            // Adds an argument for the receiver, if the function is not static - TODO: do we ever use this?
//            if (tree.meth instanceof JCFieldAccess && ((JCFieldAccess)tree.meth).selected != null && !((JCFieldAccess)tree.meth).sym.isStatic()) {
//                argSorts.add(refSort);
//            }
            int ai = 0;
            for (JCExpression e: args) {
                if (mixed) useBV = classifier.isBV(fn + "#" + (ai++));
                IDeclaration d = F.declaration(F.symbol(e.toString()),convertSort(e.type));
                boundNames.add(d.parameter().toString());
                argDecls.add(d);
            }
            useBV = outer;
            bindingScope.addAll(argDecls);
            IExpr body;
            try {
                body = mixed ? convertExprAs(expr, resultBV) : convertExpr(expr);
            } finally {
                for (int i = 0; i < argDecls.size(); i++) bindingScope.removeLast();
            }
            C_define_fun c = new C_define_fun(n, argDecls, resultSort, body);
            commands.add(c);
        }
        
    }
    
    /** Whether sym is the class of \string (compared by name, as there may be more than one symbol for it) */
    public static boolean isStringClass(Symbol sym) {
        return sym != null && sym.toString().equals("org.jmlspecs.lang.internal.string");
    }

    /** The \string methods that the SMT-LIB Strings theory defines directly (#1043) */
    public static boolean isStringBuiltin(Symbol.MethodSymbol msym) {
        if (!isStringClass(msym.owner)) return false;
        var params = msym.type.getParameterTypes();
        return switch (msym.name.toString()) {
            case "empty", "isEmpty", "length", "eq", "ne", "lt", "le", "gt", "ge", "head", "tail", "prepend", "put",
                    "insert", "remove", "substring", "startsWith", "endsWith", "get", "getUnchecked" -> true;
            case "equals" -> params.size() == 1 && params.head.tsym == msym.owner;
            case "of" -> params.size() == 1 && params.head.getTag() == TypeTag.CHAR;
            // not append(String), whose argument is a reference
            case "append" -> params.size() == 1 && (params.head.getTag() == TypeTag.CHAR || params.head.tsym == msym.owner);
            default -> false;
        };
    }

    /** The Strings theory expression for a call of msym (see isStringBuiltin); args has the receiver first,
     * unless msym is static */
    protected IExpr stringBuiltin(Symbol.MethodSymbol msym, List<IExpr> args) {
        IExpr s = args.isEmpty() ? null : args.get(0);
        IExpr a = args.size() > 1 ? args.get(1) : null;
        IExpr b = args.size() > 2 ? args.get(2) : null;
        IExpr len = s == null ? null : F.fcn(F.symbol("str.len"), s);
        var oneArg = msym.type.getParameterTypes().size() == 1;
        return switch (msym.name.toString()) {
            case "empty" -> F.unquotedString("");
            case "isEmpty" -> F.fcn(eqSym, s, F.unquotedString(""));
            case "length" -> len;
            case "eq", "equals" -> F.fcn(eqSym, s, a);
            case "ne" -> F.fcn(distinctSym, s, a);
            case "lt" -> F.fcn(F.symbol("str.<"), s, a);
            case "le" -> F.fcn(F.symbol("str.<="), s, a);
            case "gt" -> F.fcn(F.symbol("str.<"), a, s);
            case "ge" -> F.fcn(F.symbol("str.<="), a, s);
            case "get", "getUnchecked" -> F.fcn(F.symbol(stringAt), s, a);
            case "head" -> oneArg ? substr(s, zero, a) : F.fcn(F.symbol(stringAt), s, zero);
            case "tail" -> oneArg ? substr(s, a, F.fcn(F.symbol("-"), len, a)) : substr(s, F.numeral(1), F.fcn(F.symbol("-"), len, F.numeral(1)));
            case "of" -> F.fcn(F.symbol("str.from_code"), s);
            case "prepend" -> F.fcn(F.symbol("str.++"), F.fcn(F.symbol("str.from_code"), a), s);
            case "append" -> F.fcn(F.symbol("str.++"), s, msym.type.getParameterTypes().head.getTag() == TypeTag.CHAR ? F.fcn(F.symbol("str.from_code"), a) : a);
            case "put" -> F.fcn(F.symbol("str.++"), substr(s, zero, a), F.fcn(F.symbol("str.from_code"), b),
                    substrFrom(s, F.fcn(F.symbol("+"), a, F.numeral(1))));
            case "insert" -> F.fcn(F.symbol("str.++"), substr(s, zero, a), F.fcn(F.symbol("str.from_code"), b), substrFrom(s, a));
            case "remove" -> F.fcn(F.symbol("str.++"), substr(s, zero, a), substrFrom(s, F.fcn(F.symbol("+"), a, F.numeral(1))));
            case "substring" -> substr(s, a, F.fcn(F.symbol("-"), b, a));
            case "startsWith" -> F.fcn(F.symbol("str.prefixof"), a, s);
            case "endsWith" -> F.fcn(F.symbol("str.suffixof"), a, s);
            default -> throw new IllegalArgumentException("Not a \\string builtin: " + msym);
        };
    }

    private IExpr substr(IExpr s, IExpr start, IExpr length) {
        return F.fcn(F.symbol("str.substr"), s, start, length);
    }

    /** The rest of s from position start */
    private IExpr substrFrom(IExpr s, IExpr start) {
        return substr(s, start, F.fcn(F.symbol("-"), F.fcn(F.symbol("str.len"), s), start));
    }

    /** An SMT-LIB string literal for v: printable ASCII other than backslash is written as is, and every
     * other character as str.from_code, so that no escape conventions matter */
    protected IExpr stringLiteral(String v) {
        List<IExpr> parts = new LinkedList<IExpr>();
        StringBuilder sb = new StringBuilder();
        for (char ch: v.toCharArray()) {
            if (ch >= ' ' && ch <= '~' && ch != '\\') {
                sb.append(ch);
            } else {
                if (sb.length() > 0) parts.add(F.unquotedString(sb.toString()));
                sb.setLength(0);
                parts.add(F.fcn(F.symbol("str.from_code"), F.numeral(ch)));
            }
        }
        if (sb.length() > 0 || parts.isEmpty()) parts.add(F.unquotedString(sb.toString()));
        return parts.size() == 1 ? parts.get(0) : F.fcn(F.symbol("str.++"), parts);
    }

    /** The SMT condition that index v lies in the range; an open upper bound is exclusive and is 'length' */
    protected IExpr inRange(IExpr v, JmlRange range, IExpr length) {
        IExpr lo = range.lo == null ? F.numeral(0) : convertExpr(range.lo);
        IExpr hi = range.hi == null ? length : range.hi == range.lo ? lo : convertExpr(range.hi);
        boolean excl = range.hiExclusive || range.hi == null;
        return F.fcn(andSym, F.fcn(leSym, lo, v), F.fcn(F.symbol(excl ? "<" : "<="), v, hi));
    }

    // FIXME - review this
    @Override
    public void visitApply(JCMethodInvocation tree) {
        JCExpression m = tree.meth;
        if (useStrings && m instanceof JCIdent mid && mid.sym instanceof Symbol.MethodSymbol msym && isStringBuiltin(msym)) {
            List<IExpr> newargs = new LinkedList<IExpr>();
            for (JCExpression arg: tree.args) {
                newargs.add(convertExpr(arg));
            }
            // A leading heap argument, if any, is not used
            int n = (Utils.instance(context).isJMLStatic(msym) ? 0 : 1) + msym.type.getParameterTypes().size();
            while (newargs.size() > n) newargs.remove(0);
            result = stringBuiltin(msym, newargs);
            return;
        }
        if (m instanceof JCIdent) {
            String name = makeBarEnclosedString(((JCIdent)m).name.toString());
            String newname = name;
            addFcn(newname,tree);
            if (inQuant && !inTriggers && recursiveFcns.contains(((JCIdent)m).name) && combinesVariables(tree, quantifiedVars)) {
                newname = addLimitedFcn(newname, tree);
            }
            List<IExpr> newargs = new LinkedList<IExpr>();
            if (mixed && classifier.bitsToFpMethod(tree) != null) {
                // a bit pattern, as a bit-vector, to the float or double (#1391)
                newargs.add(convertExprAs(tree.args.get(0), true));
                boolean outer = useBV;
                useBV = true;
                try {
                    result = fpPredicate(((JCIdent)m).sym, newargs);
                } finally {
                    useBV = outer;
                }
                if (result != null) return;
                newargs.clear();
            }
            String fn = mixed ? fnKey(tree) : null;
            int ai = 0;
            for (JCExpression arg: tree.args) {
                // under --esc-bv=mixed each argument has its position's representation
                newargs.add(fn != null && isJavaIntegral(arg.type) ? convertExprAs(arg, classifier.isBV(fn + "#" + ai)) : convertExpr(arg));
                ai++;
            }
            if (useFP && (result = fpPredicate(fpCallee(((JCIdent)m).sym, newargs), newargs)) != null) return;
            if (!useFP && (result = fprMethod(fpCallee(((JCIdent)m).sym, newargs), newargs)) != null) return;
            if (newargs.isEmpty()) result = F.symbol(newname);
            else result = F.fcn(F.symbol(newname),newargs);
            return;

        } else if (m == null) {
            if (tree instanceof JmlBBFieldAssignment) {
                if (tree.args.size() > 6) {
                    // A havoc of the field for more than two objects: any other object keeps its value.
                    // Nested stores of the new values say the same, but with three or more z3 often times out
                    // (gitbug1352_links); with two, it is the quantified form that does (java-io-PrintWriter) (#1352)
                    IExpr newField = convertExpr(tree.args.get(0));
                    IExpr oldField = convertExpr(tree.args.get(1));
                    IExpr.ISymbol o = F.symbol("o");
                    List<IExpr> cases = new LinkedList<>();
                    for (int k = 2; k < tree.args.size(); k += 2) cases.add(F.fcn(eqSym, o, convertExpr(tree.args.get(k))));
                    cases.add(F.fcn(eqSym, F.fcn(selectSym, newField, o), F.fcn(selectSym, oldField, o)));
                    result = F.forall(List.of(F.declaration(o, refSort)), F.fcn(orSym, cases));
                    return;
                }
                IExpr.IFcnExpr right = F.fcn(F.symbol("store"),
                        convertExpr(tree.args.get(1)),
                        convertExpr(tree.args.get(2)),
                        mixed ? convertExprAs(tree.args.get(3), classifier.isBV(tree.args.get(0))) : convertExpr(tree.args.get(3))
                        );
                if (tree.args.size() == 6) { // a havoc for two objects
                    right = F.fcn(F.symbol("store"), right, convertExpr(tree.args.get(4)),
                            mixed ? convertExprAs(tree.args.get(5), classifier.isBV(tree.args.get(0))) : convertExpr(tree.args.get(5)));
                }
                result = F.fcn(eqSym, convertExpr(tree.args.get(0)),right);
                return;
            } else if (tree instanceof JmlBBArray2DHavoc havoc) {
                // havoc of multi-dimensional array
                IExpr topId = convertExpr(tree.args.get(0));
                IExpr newId = convertExpr(tree.args.get(1));
                IExpr oldId = convertExpr(tree.args.get(2));
                IExpr arr = convertExpr(tree.args.get(3));
                JCExpression range2 = tree.args.get(4);
                JCExpression range1 = tree.args.get(5);
                // Open bounds use the encoding of Java's .length (#921); the column bound is the length of row i
                IExpr arrLength = convertExpr(treeutils.makeLength(tree, tree.args.get(3)));
                IExpr lengthFcn = ((IExpr.IFcnExpr)arrLength).args().get(0);
                IExpr.ISymbol i = F.symbol("i");
                IExpr.ISymbol j = F.symbol("j");
                IExpr.ISymbol r = F.symbol("r");
                IExpr row = F.fcn(selectSym, F.fcn(selectSym, topId, arr), i); // arr[i]
                // in range2: lo <= i <= hi (or i < hi, or i < arr.length when hi is open)
                IExpr inRows = inRange(i, (JmlRange)range2, arrLength);
                IExpr inCols = inRange(j, (JmlRange)range1, F.fcn(selectSym, lengthFcn, row));
                // Each reference r that is not a row in range keeps its old element array
                IExpr notARow = F.forall(List.of(F.declaration(i, intSort)),
                        F.fcn(orSym, F.fcn(notSym, inRows), F.fcn(distinctSym, row, r)));
                IExpr others = F.forall(List.of(F.declaration(r, refSort)),
                        F.fcn(impliesSym, notARow,
                                F.fcn(eqSym, F.fcn(selectSym, newId, r), F.fcn(selectSym, oldId, r))));
                // Within a row in range, elements outside the column range keep their values
                IExpr kept = F.forall(List.of(F.declaration(i, intSort)),
                        F.fcn(impliesSym, inRows,
                                F.forall(List.of(F.declaration(j, intSort)),
                                        F.fcn(impliesSym, F.fcn(notSym, inCols),
                                                F.fcn(eqSym,
                                                        F.fcn(selectSym, F.fcn(selectSym, oldId, row), j),
                                                        F.fcn(selectSym, F.fcn(selectSym, newId, row), j))))));
                result = F.fcn(andSym, others, kept);
                //System.out.println("HAVOC " + smt.smtConfig.defaultPrinter.toString(result));
                return;
            } else if (tree instanceof JmlBBArrayAssignment) {
                if (tree.args.length() <= 3) {
                    // havoc of single-dimensional array
                    // havocs #1[#2]
                    // [0] = store([1],[2], [2] == null ? select([1],[2]) : select([0],[2]))
                    
                    IExpr arg0 = convertExpr(tree.args.get(0));
                    IExpr arg2 = convertExpr(tree.args.get(2));
                    IExpr.IFcnExpr sel = F.fcn(selectSym,
                            arg0,
                            arg2
                            );

                    // A null array has no elements to change. Without saying so, z3 is very slow if the array is known to be null, as
                    // the viewedArray of most lists is (gitbug1352_gaps) (#1352)
                    IExpr old = convertExpr(tree.args.get(1));
                    IExpr elems = F.fcn(F.symbol("ite"), F.fcn(eqSym, arg2, nullSym), F.fcn(selectSym, old, arg2), sel);
                    IExpr.IFcnExpr newarray = F.fcn(F.symbol("store"), old, arg2, elems);
                    result = F.fcn(eqSym, arg0,newarray);
                    
                } else if (tree.args.size() == 4) {
                    // Assignment  #1[#2] = #3
                    // JML primitive array-like case
                    // [0] = store([1], [2], [3])
                    IExpr.IFcnExpr right = F.fcn(F.symbol("store"),
                            convertExpr(tree.args.get(1)),
                            convertExpr(tree.args.get(2)),
                            convertExpr(tree.args.get(3))
                            );
                    result = F.fcn(eqSym, convertExpr(tree.args.get(0)),right);
                    
                } else {
                    // 2D Assignment: #1[#2][#3] = #4
                    // [0] = store([1],[2], store(select([1],[2]),[3],[4]))
                    IExpr.IFcnExpr sel = F.fcn(selectSym,
                            convertExpr(tree.args.get(1)),
                            convertExpr(tree.args.get(2))
                            );
                    IExpr.IFcnExpr newarray = F.fcn(F.symbol("store"),
                            sel,
                            mixed ? convertExprAs(tree.args.get(3), false) : convertExpr(tree.args.get(3)),
                            mixed ? convertExprAs(tree.args.get(4), classifier.isBV(tree.args.get(0))) : convertExpr(tree.args.get(4))
                            );

                    IExpr.IFcnExpr right = F.fcn(F.symbol("store"),
                            convertExpr(tree.args.get(1)),
                            convertExpr(tree.args.get(2)),
                            newarray
                            );
                    result = F.fcn(eqSym, convertExpr(tree.args.get(0)),right);
                }
                return;
            }
        } else if (m instanceof JCFieldAccess fa) {
            if (fa.toString().equals("org.jmlspecs.lang.internal.TYPE.of")) { // FIXME - this should be made obsolete
                List<IExpr> newargs = new LinkedList<IExpr>();
                for (JCExpression arg: tree.args) {
                    newargs.add(convertExpr(arg));
                }
                result = F.fcn(F.symbol("_JMLT_" + (tree.args.length()-1)),newargs);
           } else {
                String name = fa.name.toString();
                String newname = null;
                if (Utils.instance(context).isJMLStatic(fa.sym)) {
                    // FIXME The fully qualifiedness should be done in BasicBlocking
                    newname = "_" + m.toString();
                    addFcn(newname,tree);
                } else {
                    newname = fa.sym.owner.toString() + "." + name;
                    addFcn(newname,tree);
                }
                List<IExpr> newargs = new LinkedList<IExpr>();
                if (!Utils.instance(context).isJMLStatic(fa.sym)) {
                    newargs.add(convertExpr(fa.selected));
                }
                for (JCExpression arg: tree.args) {
                    newargs.add(convertExpr(arg));
                }
                var sym = F.symbol(makeBarEnclosedString(newname));
                result = newargs.isEmpty() ? sym : F.fcn(sym,newargs);
            }
            
        }
    }
    
    /** Converts a JML function-like expression: 
     * \type, \typeof, <:, \nonnullelements
     *
     */
    @Override
    public void visitJmlMethodInvocation(JmlMethodInvocation that) {
        if (that.kind == lockltKind || that.kind == lockleKind) {
            // a <#= b is a <# b || a == b (#117)
            declareLockOrder();
            IExpr a = convertExpr(that.args.get(0));
            IExpr b = convertExpr(that.args.get(1));
            IExpr lt = F.fcn(F.symbol(LOCKLT), a, b);
            result = that.kind == lockltKind ? lt : F.fcn(orSym, F.fcn(eqSym, a, b), lt);
            return;
        }
        if (that.kind == bsmaxKind) {
            // An uninterpreted function of the set; JmlAssertionAdder assumes its properties (#117)
            if (!lockMaxDeclared) {
                lockMaxDeclared = true;
                startCommands.add(new C_declare_fun(F.symbol(LOCKMAX),
                        Arrays.asList(new ISort[]{convertSort(that.args.get(0).type)}), refSort));
            }
            result = F.fcn(F.symbol(LOCKMAX), convertExpr(that.args.get(0)));
            return;
        }
        if (that.kind == typelcKind) {
            Type t = that.args.get(0).type;
            addType(t);
            result = that.javaType ? javaTypeSymbol(t) : jmlTypeSymbol(t);
            return;
        }
        if (that.kind == TYPEofKind) {
            int n = that.args.size()-1;
            //System.out.println("TYPEOF " + that.args.getClass() + " " + that.args.size() + " " + that.args);
            List<IExpr> newargs = convertExprList(that.args);
            IExpr head = newargs.get(0);
            switch (n) {
              case 0: result = F.fcn(F.symbol("_JMLT_" + n), head); break;
              case 1: result = F.fcn(F.symbol("_JMLT_" + n), head, newargs.get(1)); break;
              case 2: result = F.fcn(F.symbol("_JMLT_" + n), head, newargs.get(1), newargs.get(2)); break;
              case 3: result = F.fcn(F.symbol("_JMLT_" + n), head, newargs.get(1), newargs.get(2), newargs.get(3)); break;
              default: {
                Utils.debugOut().println("SMTTranslator not implemented for more than 3 type arguments: " + n);
                result = F.fcn(F.symbol("_JMLT_" + n), newargs.get(0), newargs.get(1), newargs.get(2));
                break;
              }
            }
            return;
        }
        Integer mulWidth = mixed && that.kind == null ? wrappingMul(that) : null;
        if (mulWidth != null && classifier.isBV(that.name.endsWith("ok#|") ? that.args.get(0) : that)) {
            // in a bit-vector group (#1391): bvmul wraps; the range check multiplies exactly in twice the width
            IExpr a = convertExprAs(that.args.get(0), true), b = convertExprAs(that.args.get(1), true);
            if (that.name.endsWith("ok#|")) {
                List<IIndex> w = new LinkedList<>(); w.add(F.numeral(mulWidth));
                List<IIndex> lo = new LinkedList<>(); lo.add(F.numeral(mulWidth-1)); lo.add(F.numeral(0));
                IExpr p = F.fcn(F.symbol("bvmul"), F.fcn(F.id(F.symbol("sign_extend"), w), a), F.fcn(F.id(F.symbol("sign_extend"), w), b));
                result = F.fcn(eqSym, F.fcn(F.id(F.symbol("sign_extend"), w), F.fcn(F.id(F.symbol("extract"), lo), p)), p);
            } else {
                result = F.fcn(F.symbol("bvmul"), a, b);
            }
            return;
        }
        List<IExpr> newargs = convertExprList(that.args);
        if (that.kind == typeofKind) {
            ISymbol s = that.javaType ? F.symbol("javaTypeOf") : F.symbol("jmlTypeOf");
            result = F.fcn(s, newargs);
        } else if (that.kind == nonnullelementsKind) {
            result = F.fcn(F.symbol(nonnullelements), newargs);
        } else if (that.kind == elemtypeKind) {
            result = F.fcn(F.symbol(arrayElemType), newargs);
        } else if (that.kind == arraytypeKind) {
            if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(MAKEJMLARRAYsym, newargs);
            } else {
                result = F.fcn(F.symbol(MAKEJAVAARRAYTYPE), newargs);
            }
        } else if (that.kind == isarrayKind) {
            if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(F.symbol("_isJMLArrayType"), newargs);
            } else {
                result = F.fcn(F.symbol("_isArrayType"), newargs);                
            }
        } else if (that.kind == sameKind || that.kind == oldKind) { // old has already been translated
            result = newargs.get(0);
        } else if (that.kind == erasureKind) {
            if (that.args.get(0).type == com.sun.tools.javac.comp.JmlAttr.instance(context).syms.classType) {
                result = F.fcn(F.symbol("erasure_java"), newargs);
            } else if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(F.symbol("|`erasure|"), newargs);
            } else {
                log.error("jml.internal","Unexpected argument type " + that.args.get(0).type + " " + that);
                result = null;
            }
        } else if (that.kind == typearg1Kind) {
            if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(F.symbol("typearg1"), newargs);
            } else {
                log.error("jml.internal","Unexpected argument type " + that.args.get(0).type + " " + that);
                result = null;
            }
        } else if (that.kind == typearg2Kind) {
            if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(F.symbol("typearg2"), newargs);
            } else {
                log.error("jml.internal","Unexpected argument type " + that.args.get(1).type + " " + that);
                result = null;
            }
        } else if (that.kind == typearg3Kind) {
            if (that.args.get(0).type.tsym == TYPE) {
                result = F.fcn(F.symbol("typearg3"), newargs);
            } else {
                log.error("jml.internal","Unexpected argument type " + that.args.get(2).type + " " + that);
                result = null;
            }
        } else if (that.kind == typeargKind) {
            if (that.args.get(0).type.tsym == TYPE) {
                // FIXME: Needs a default option
                result = F.fcn(iteSym, F.fcn(eqSym, newargs.get(1), F.numeral(1)),
                            F.fcn(F.symbol("typearg1"), newargs.get(0)),
                        F.fcn(iteSym, F.fcn(eqSym, newargs.get(1), F.numeral(2)), 
                            F.fcn(F.symbol("typearg2"), newargs.get(0)),
                            F.fcn(F.symbol("typearg3"), newargs.get(0)))
                        );
            } else {
                log.error("jml.internal","Unexpected argument type " + that.args.get(0).type + " " + that);
                result = null;
            }
        } else if (that.kind == typeargsKind) {
            // NEEDS WORK
            result = null;
        } else if (that.kind == distinctKind) {
            result = F.fcn(distinctSym, newargs);
        } else if (that.kind == concatKind) {
            if (newargs.size() != 0) {
               Iterator<IExpr> iter = newargs.iterator();
               result = iter.next();
               while (iter.hasNext()) {
                   result = F.fcn(F.symbol(concat), result, iter.next());
               }
            } else {
                // ERROR - or empty string?
                result = null;
            }
        } else if (that.kind == null) {
            result = F.fcn(F.symbol(that.name), newargs);
        } else if (that.kind == subtypeofKind) {
            result = F.fcn(F.symbol(JMLSUBTYPEP), newargs);
        } else if (that.kind == subtypeofeqKind) {
            result = F.fcn(F.symbol(JMLSUBTYPE), newargs);
        } else if (that.kind == jsubtypeofKind) {
            result = F.fcn(F.symbol(JAVASUBTYPEP), newargs);
        } else if (that.kind == jsubtypeofeqKind) {
            result = F.fcn(F.symbol(JAVASUBTYPE), newargs);
        } else if (that.meth != null) {
            // Built-in methods
            String n = that.meth.toString();
            if (n.equals("shortValue") || n.equals("byteValue") || n.equals("charValue") || n.equals("longValue")) n = "intValue";
            else if ((n.equals("floatValue") || n.equals("doubleValue")) && !useFP) declareFpValue();
            result = F.fcn(F.symbol(n),newargs);
        } else {
            result = newargs.get(0); // FIXME - this is needed for \old and \pre but a better solution should be found (cf. testLabeled)
        }
    }

    /** Whether floatValue and doubleValue (the unboxed value of a Float or Double) are declared (for --fpreal) */
    boolean fpValueDeclared;

    protected void declareFpValue() {
        if (fpValueDeclared) return;
        fpValueDeclared = true;
        List<ISort> args = Arrays.asList(refSort);
        ISort s = fpr.sort();
        startCommands.add(new C_declare_fun(F.symbol("floatValue"), args, s));
        startCommands.add(new C_declare_fun(F.symbol("doubleValue"), args, s));
    }

    @Override
    public void visitNewClass(JCNewClass tree) {
        shouldNotBeCalled(tree);
        super.visitNewClass(tree);
    }

    @Override
    public void visitNewArray(JCNewArray tree) {
        shouldNotBeCalled(tree);
        super.visitNewArray(tree);
    }

    @Override
    public void visitAssign(JCAssign tree) {
        shouldNotBeCalled(tree);
        super.visitAssign(tree);
    }

    @Override
    public void visitAssignop(JCAssignOp tree) {
        shouldNotBeCalled(tree);
        super.visitAssignop(tree);
    }

    @Override
    public void visitUnary(JCUnary tree) {
        JCTree.Tag op = tree.getTag();
        IExpr arg = convertExpr(tree.arg);
        LinkedList<IExpr> args = new LinkedList<IExpr>();
        args.add(arg);
        switch (op) {
            case NOT:
                result = F.fcn(notSym, args);
                break;
            case NEG:
                if (useFP && isFloating(tree.arg.type.getTag()))
                    result = F.fcn(F.symbol("fp.neg"), args);
                else if (isFloating(tree.arg.type.getTag()))
                    result = fpr.neg(arg);
                else if (useBV) 
                    result = F.fcn(F.symbol("bvneg"), args);
                else
                    result = F.fcn(F.symbol("-"), args);
                break;
            case COMPL:
                if (useBV) 
                    result = F.fcn(F.symbol("bvnot"), args);
                else
                    result = F.fcn(F.symbol("-"), F.fcn(F.symbol("-"), arg), F.numeral(1));
                break;
                
            default:
                log.error("jml.internal","Don't know how to translate expression to SMTLIB: " + JmlPretty.write(tree));
                throw new RuntimeException();
        }
    }
    
    @Override public void visitParens(JCParens that) {
        // Since SMT-LIB consists of S-expressions, we do not need to 
        // add additional parentheses for resolving precedence
        super.visitParens(that);
    }


    @Override
    public void visitBinary(JCBinary tree) {
    	if (tree.lhs == null) Utils.debugOut().println("NULL LHS IN " + tree);
    	else if (tree.lhs.type == null) Utils.debugOut().println("NULL LHS TYPE IN " + tree);
    	if (tree.rhs == null) Utils.debugOut().println("NULL RHS IN " + tree);
    	else if (tree.rhs.type == null) Utils.debugOut().println("NULL RHS TYPE IN " + tree);
    	try {
        JCTree.Tag op = tree.getTag();
        IExpr lhs = convertExpr(tree.lhs);
        IExpr rhs = convertExpr(tree.rhs);
        TypeTag tlhs = tree.lhs.type.getTag();
        TypeTag trhs = tree.rhs.type.getTag();
        boolean isReal = false;
        boolean isInt = false;
        boolean isSeq = tree.type.tsym == SEQ;
        boolean isString = tree.lhs.type.tsym == STRING || tree.rhs.type.tsym == STRING;
        if (tree.lhs.type.tsym == REAL || tree.rhs.type.tsym == REAL) {
            isReal = true;
        } else if (tree.lhs.type.tsym == BIGINT || tree.rhs.type.tsym == BIGINT) {
            isInt = true;
        } else if (tlhs == TypeTag.DOUBLE || trhs == TypeTag.DOUBLE ||
                tlhs == TypeTag.FLOAT || trhs == TypeTag.FLOAT) {
            if (useFP) {
                result = fpBinary(tree, lhs, rhs);
            } else {
                result = fprBinary(tree, lhs, rhs);
            }
            if (result != null) return;
            isReal = true;
        }
        if (useBV) {
            if (isReal) {
                // skip
            } else if (tree.type.getTag() == TypeTag.BOOLEAN) {
                TypeTag max = bits(tlhs) > bits(trhs) ? tlhs : trhs;
                // Numeric operands are promoted to at least int, as in Java, so that a char is compared as unsigned (#1020)
                if (bits(max) > 0 && bits(max) < 32) max = TypeTag.INT;
                lhs = castBV(max,tree.lhs.type.getTag(),lhs);
                rhs = castBV(max,tree.rhs.type.getTag(),rhs);
            } else {
                lhs = castBV(tree.type.getTag(),tlhs,lhs);
                rhs = castBV(tree.type.getTag(),trhs,rhs);
            }
        }
        LinkedList<IExpr> args = new LinkedList<IExpr>();
        args.add(lhs);
        args.add(rhs);
        switch (op) {
            case EQ:
                if (tree.lhs.type.tsym == RANGE) {
                    result = F.fcn(F.symbol(rangeeq), args);
                } else {
                    result = F.fcn(eqSym, args);
                }
                break;
            case NE:
                if (tree.lhs.type.tsym == RANGE) {
                    result = F.fcn(notSym,F.fcn(F.symbol(rangeeq), args));
                } else {
                    result = F.fcn(distinctSym, args);
                }
                break;
            case AND:
                result = F.fcn(andSym, args);
                break;
            case OR:
                result = F.fcn(orSym, args);
                break;
            case LT:
                if (isReal)
                    result = F.fcn(F.symbol("<"), args);
                else if (useBV) 
                    result = F.fcn(F.symbol("bvslt"), args);
                else if (isString)
                    result = F.fcn(F.symbol(stringlt), args);
                else
                    result = F.fcn(F.symbol("<"), args);
                break;
            case LE:
                if (isReal)
                    result = F.fcn(F.symbol("<="), args);
                else if (useBV) 
                    result = F.fcn(F.symbol("bvsle"), args);
                else if (isString)
                    result = F.fcn(F.symbol(stringle), args);
                else
                    result = F.fcn(F.symbol("<="), args);
                break;
            case GT:
                if (isReal)
                    result = F.fcn(F.symbol(">"), args);
                else if (useBV) 
                    result = F.fcn(F.symbol("bvsgt"), args);
                else if (isString)
                    result = F.fcn(F.symbol(stringgt), args);
                else
                    result = F.fcn(F.symbol(">"), args);
                break;
            case GE:
                if (isReal)
                    result = F.fcn(F.symbol(">="), args);
                else if (useBV) 
                    result = F.fcn(F.symbol("bvsge"), args);
                else if (isString)
                    result = F.fcn(F.symbol(stringge), args);
                else
                    result = F.fcn(F.symbol(">="), args);
                break;
            case PLUS:
                if (isReal) {
                    result = F.fcn(F.symbol("+"), args);
                } else if (useBV) {
                    result = F.fcn(F.symbol("bvadd"), args);
                } else if (isInt) {
                    result = F.fcn(F.symbol("+"), args);
                } else if (isString) {
                    if (useStrings) {
                        result = F.fcn(F.symbol("str.++"), lhs, tree.rhs.type.getTag() == TypeTag.CHAR ? F.fcn(F.symbol("str.from_code"), rhs) : rhs);
                    } else if (tree.rhs.type.getTag() == TypeTag.CHAR) {
                        result = F.fcn(F.symbol("store"), lhs, F.fcn(selectSym,lengthSym,lhs), rhs);
                    } else {
                        result = F.fcn(F.symbol(concat), args);
                    }
                } else {
                    result = F.fcn(F.symbol("+"), args);
                }
                break;
            case MINUS:
                if (isReal) {
                    result = F.fcn(F.symbol("-"), args);
                } else if (useBV)
            		result = F.fcn(F.symbol("bvsub"), args);
            	else
            		result = F.fcn(F.symbol("-"), args);
                break;
            case MUL:
                if (isReal) {
                    result = F.fcn(F.symbol("*"), args);
                } else if (useBV)
            		result = F.fcn(F.symbol("bvmul"), args);
            	else {
                    if (!isNumeral(lhs) && !isNumeral(rhs)) nonlinear = true;
            		result = F.fcn(F.symbol("*"), args);
            	}
                break;
            case DIV:
                // FIXME - what kinds of primitive types should be expected
                if (isReal)
                    result = F.fcn(F.symbol("/"), args);
                else if (useBV)
                    // bvsdiv truncates towards zero
                	result = F.fcn(F.symbol("bvsdiv"), args);
                else {
                    // div truncates towards minus infinity, java / truncates towards 0
                    // lhs / rhs ===  lhs >= 0 ? lhs div rhs : (-lhs) div (-rhs)
//                    result = F.fcn(iteSym, 
//                            F.fcn(F.symbol(">="),  args.get(0), zero), 
//                            F.fcn(F.symbol("div"), args),
//                            F.fcn(F.symbol("div"), F.fcn(F.symbol("-"), args.get(0)), F.fcn(F.symbol("-"), args.get(1)))
//                            );
                    if (!isNumeral(rhs)) nonlinear = true;
                    if (inUntriggeredQuant && !isNumeral(rhs)) result = quantDivMod(cdivq, args);
                    else {
                        result = F.fcn(F.symbol("|#cdiv#|"), args);
                        if (!inQuant) groundDivMods.add(new GroundDivMod(cdivq, args, result));
                    }
                }
                break;
            case MOD:
                // bvsrem from the BitBVector theory is what matches Java behavior
                // mod in the Ints theory does not - it produces modulo (always positive) not remainders
                // There is no mod in the Reals theory, so we have to do the round toward 0 by hand
                TypeTag tag = tree.type.getTag();
                if (useBV && !isReal)
                    result = F.fcn(F.symbol("bvsrem"), args);
                else if (isReal) {
                    result = F.fcn(iteSym, 
                            F.fcn(F.symbol("="), F.fcn(F.symbol(">="),  args.get(0), F.decimal("0.0")), F.fcn(F.symbol(">="),  args.get(1), F.decimal("0.0"))), 
                            F.fcn(F.symbol("-"), args.get(0), F.fcn(F.symbol("*"), args.get(1), F.fcn(F.symbol("to_real"), F.fcn(F.symbol("to_int"), F.fcn(F.symbol("/"), args))))),
                            F.fcn(F.symbol("-"), args.get(0), F.fcn(F.symbol("*"), args.get(1), F.fcn(F.symbol("-"), F.fcn(F.symbol("to_real"), F.fcn(F.symbol("to_int"), F.fcn(F.symbol("-"), F.fcn(F.symbol("/"), args)))))))
                            );
                } else if (inUntriggeredQuant && !isNumeral(rhs)) {
                    nonlinear = true;
                    result = quantDivMod(cmodq, args);
                } else {  // lhs % rhs === lhs >= 0 ? lhs mod rhs : - ( (-lhs) mod rhs )
                    if (!isNumeral(rhs)) nonlinear = true;
                    result = F.fcn(iteSym, 
                            F.fcn(F.symbol(">="),  args.get(0), zero), 
                            F.fcn(F.symbol("-"), args.get(0), F.fcn(F.symbol("*"), args.get(1), F.fcn(F.symbol("div"), args))),
                            F.fcn(F.symbol("-"), args.get(0), F.fcn(F.symbol("*"), args.get(1), F.fcn(F.symbol("div"), F.fcn(F.symbol("-"), args.get(0)), F.fcn(F.symbol("-"), args.get(1)))))
                            );
                    //result = F.fcn(F.symbol("|#cmod#|"), args);
                    if (!inQuant) groundDivMods.add(new GroundDivMod(cmodq, args, result));
                }
//                result = F.fcn(iteSym, 
//                        F.fcn(F.symbol(">="),  args.get(0), F.numeral(0)), 
//                        F.fcn(F.symbol("mod"), args),
//                        F.fcn(F.symbol("-"), F.fcn(F.symbol("mod"), F.fcn(F.symbol("-"), args.get(0)), args.get(1)))
//                        );
                break;
                // FIXME - implement bit operations
            case BITAND:
            case BITOR:
            case BITXOR:
                if (tree.type.getTag() == TypeTag.BOOLEAN) {
                    result = F.fcn(op == JCTree.Tag.BITAND ? andSym : op == JCTree.Tag.BITOR ? orSym : F.symbol("distinct"), args);
                } else if (useBV) {
                    result = F.fcn(F.symbol(op == JCTree.Tag.BITAND ? "bvand" : op == JCTree.Tag.BITOR ? "bvor" : "bvxor"), args);
                } else {
                    Long c = BitwiseInt.exactConstant(tree.lhs, tree.rhs, this::definition);
                    if (c == null) notImplBV(tree, "Bit-operation " + op);
                    IExpr x = c.equals(BitwiseInt.constantValue(tree.rhs, this::definition)) ? lhs : rhs;
                    result = bitwiseWithConstant(op, x, c);
                }
                break;
            case SL:
            case SR:
            case USR:
                if (useBV) {
                    String fn = op == JCTree.Tag.SL ? "bvshl" : op == JCTree.Tag.SR ? "bvashr" : "bvlshr";
                    result = F.fcn(F.symbol(fn), lhs, maskShiftDistance(tree, rhs));
                } else {
                    Long dist = literalShiftDistance(tree.rhs);
                    if (dist == null) {
                        if (op == JCTree.Tag.SL) Utils.debugOut().println("SMT SL BAD " + tree);
                        notImplBV(tree, "Bit-operation " + op);
                    }
                    result = shiftByLiteral(op, tree.lhs.type, lhs, dist);
                }
                break;
            default:
                log.error("jml.internal","Don't know how to translate expression to SMTLIB: " + JmlPretty.write(tree));
                throw new RuntimeException();
        }
    	} catch (JmlBVException e) {
    	    throw e;
        } catch (Exception e) {
            log.error("jml.internal","Exception while translating expression to SMTLIB: " + JmlPretty.write(tree));
        	Utils.debugOut().println("EXCEPTION IN SUBEXPR OF " + tree);
        	Utils.conditionalPrintStack(e);
        	throw e;
        }
    }

    private IExpr powToNumeral(int i) {
        if (i < 63) return F.numeral(1L<<i);
        else return F.numeral(java.math.BigInteger.ONE.shiftLeft(i).toString());

    }

    /** Whether e names the heap of a non-static field (an SMT array from objects to values), as addConstant declares it */
    protected boolean isFieldHeap(JCExpression e) {
        return e instanceof JCIdent id && id.sym != null && id.sym.owner instanceof Symbol.ClassSymbol
                && !Utils.instance(context).isJMLStatic(id.sym) && !id.sym.name.toString().equals("this");
    }

    protected boolean isJavaIntegral(Type t) {
        return t != null && BitwiseInt.isIntegral(t.getTag());
    }

    /** The bit-vector e, of the width of integral type tag, as an Int: unsigned for char, else signed */
    protected IExpr bvToInt(TypeTag tag, IExpr e) {
        int w = bits(tag);
        IExpr nat = F.fcn(F.symbol("bv2nat"), e);
        if (tag == TypeTag.CHAR) return nat;
        return F.fcn(iteSym, F.fcn(F.symbol("bvslt"), e, F.hex("0".repeat(w/4))),
                F.fcn(F.symbol("-"), nat, powToNumeral(w)), nat);
    }

    /** The SMT name of a field read o.f, as visitSelect declares it */
    protected String fieldEncName(JCFieldAccess tree) {
        String ostr = className(tree.sym.owner);
        String nstr = tree.name.toString();
        if (!nstr.startsWith(ostr)) nstr = ostr + "_" + nstr;
        return makeBarEnclosedString(nstr);
    }

    /** Whether tree is a read of a field (not a length, a range part, ...), as visitSelect translates it */
    protected boolean isFieldRead(JCFieldAccess tree) {
        JCExpression object = tree.selected;
        if (object == null || object.type == null || tree.sym == null) return false;
        if (object.type.tsym == RANGE) return false;
        if (object.type.tsym == TYPE && tree.sym.name.toString().equals("numargs")) return false;
        return tree.sym.name != names.length || !object.type.tsym.toString().startsWith("org.jmlspecs.lang");
    }

    /** Whether aa is an element of a Java array (held in the arrays_ heap), not of a string or JML container */
    protected boolean isJavaArrayAccess(JmlBBArrayAccess aa) {
        if (aa.arraysId == null) return false;
        if (useStrings && aa.indexed.type.tsym == STRING) return false;
        return !typeString(aa.indexed.type).startsWith("org_jmlspecs_lang_");
    }

    /** Under --esc-bv=mixed, the classifier's name for the function a call of a named method applies, or null */
    /** The width (32 or 64) of a wrapping multiplication |#mulNN#| or its range check |#mulNNok#| that the adder
     *  writes for Int arithmetic, or null */
    protected /*@nullable*/ Integer wrappingMul(JmlMethodInvocation tree) {
        if (tree.name == null || tree.args.size() != 2) return null;
        return switch (tree.name) {
            case "|#mul32#|", "|#mul32ok#|" -> 32;
            case "|#mul64#|", "|#mul64ok#|" -> 64;
            default -> null;
        };
    }

    protected /*@nullable*/ String fnKey(JCMethodInvocation tree) {
        return tree.meth instanceof JCIdent mid ? "fn:" + mid.name.toString() : null;
    }

    /** --esc-bv=mixed (#1391), following KotlinSL#299: union-find over the integer values of one BasicProgram. A node is
     *  a variable or field (by SMT name), the elements of the Java arrays of one element type, or an expression node.
     *  Arithmetic, casts, conditionals, comparisons, definitions and heap stores join their operands' nodes; array
     *  indexes, lengths, quantified variables, function arguments and results and \bigint or \real operands join
     *  nothing, so stay Int. A group holding a bitwise operation with no exact Int form (BitwiseInt) is bit-vector. */
    protected class IntClassifier extends JmlTreeScanner {
        private final Map<Object,Object> parent = new HashMap<>();
        private final List<Object> seeds = new LinkedList<>();
        private final Set<Object> bvRoots = new HashSet<>();
        private final Set<Name> bound = new HashSet<>();
        private Object last;
        private JCTree lastTree;

        IntClassifier(BasicProgram program) {
            for (BasicProgram.BasicBlock b: program.blocks()) {
                for (JCStatement st: b.statements()) {
                    if (st instanceof JCVariableDecl d) {
                        Object v = node(d.init);
                        if (isJavaIntegral(d.type)) union(key(d), v);
                    } else if (st instanceof JmlStatementExpr se) {
                        node(se.expression);
                    }
                }
            }
            for (JCExpression e: program.background()) node(e);
            for (BasicProgram.Definition d: program.definitions()) {
                Object v = node(d.value);
                if (isJavaIntegral(d.id.type)) union(key(d.id), v);
            }
            for (Object sd: seeds) bvRoots.add(find(sd));
        }

        boolean anyBV() { return !bvRoots.isEmpty(); }

        /** Whether the value of t (an expression or a declaration) is a bit-vector */
        boolean isBV(Object t) {
            Object k = key(t);
            return parent.containsKey(k) && bvRoots.contains(find(k));
        }

        Object key(Object t) {
            if (t instanceof JCParens p) return key(p.expr);
            if (t instanceof JCVariableDecl d) return "v:" + makeBarEnclosedString(d.name.toString());
            if (t instanceof JCIdent id) {
                if (id.name.toString().startsWith(arrays_) && id.type instanceof Type.ArrayType at) return "a:" + at.getComponentType();
                return "v:" + makePQBarEnclosedString(id);
            }
            if (t instanceof JmlBBArrayAccess aa && isJavaArrayAccess(aa)) return key(aa.arraysId);
            if (t instanceof JCFieldAccess fa && isFieldRead(fa)) return "v:" + fieldEncName(fa);
            return t;
        }

        private Object find(Object x) {
            Object root = x;
            Object p;
            while ((p = parent.get(root)) != null && p != root) root = p;
            while (x != root) { Object nx = parent.put(x, root); x = nx == null ? root : nx; }
            return root;
        }

        private void union(Object a, Object b) {
            if (a == null || b == null) return;
            parent.putIfAbsent(a, a);
            parent.putIfAbsent(b, b);
            Object ra = find(a), rb = find(b);
            if (ra != rb) parent.put(rb, ra);
        }

        /** The node of e's integer value after joining the nodes inside it, or null */
        private Object node(JCExpression e) {
            if (e == null) return null;
            scan(e);
            Object r = lastTree == e ? last : null;
            lastTree = e;
            last = r;
            return r;
        }

        private void result(JCTree t, Object v) { lastTree = t; last = v; }

        private boolean isComparison(JCTree.Tag op) {
            return op == JCTree.Tag.EQ || op == JCTree.Tag.NE || op == JCTree.Tag.LT || op == JCTree.Tag.LE || op == JCTree.Tag.GT || op == JCTree.Tag.GE;
        }

        @Override public void visitIdent(JCIdent tree) {
            String n = tree.name.toString();
            boolean arrays = n.startsWith(arrays_) && tree.type instanceof Type.ArrayType;
            boolean hardInt = bound.contains(tree.name) || n.startsWith(Strings.feasCheckVar);
            result(tree, (isJavaIntegral(tree.type) || arrays) && !hardInt ? key(tree) : null);
        }

        @Override public void visitLiteral(JCLiteral tree) { result(tree, null); }

        @Override public void visitParens(JCParens tree) { result(tree, node(tree.expr)); }

        @Override public void visitBinary(JCBinary tree) {
            Object l = node(tree.lhs), r = node(tree.rhs);
            JCTree.Tag op = tree.getTag();
            boolean intOperands = isJavaIntegral(tree.lhs.type) && isJavaIntegral(tree.rhs.type);
            if (intOperands && isComparison(op)) {
                union(tree, l);
                union(tree, r);
                result(tree, null);
            } else if (intOperands && isJavaIntegral(tree.type)) {
                parent.putIfAbsent(tree, tree);
                union(tree, l);
                union(tree, r);
                if (!BitwiseInt.hasExactIntForm(op, tree.lhs, tree.rhs, SMTTranslator.this::definition)) seeds.add(tree);
                result(tree, tree);
            } else {
                result(tree, null);
            }
        }

        @Override public void visitUnary(JCUnary tree) {
            Object a = node(tree.arg);
            if (isJavaIntegral(tree.type) && isJavaIntegral(tree.arg.type)) {
                parent.putIfAbsent(tree, tree);
                union(tree, a);
                result(tree, tree);
            } else {
                result(tree, null);
            }
        }

        @Override public void visitTypeCast(JCTypeCast tree) {
            Object a = node(tree.expr);
            if (isJavaIntegral(tree.type) && isJavaIntegral(tree.expr.type)) {
                parent.putIfAbsent(tree, tree);
                union(tree, a);
                result(tree, tree);
            } else {
                result(tree, null);
            }
        }

        @Override public void visitConditional(JCConditional tree) {
            node(tree.cond);
            Object t = node(tree.truepart), f = node(tree.falsepart);
            if (isJavaIntegral(tree.type)) {
                parent.putIfAbsent(tree, tree);
                union(tree, t);
                union(tree, f);
                result(tree, tree);
            } else {
                result(tree, null);
            }
        }

        @Override public void visitSelect(JCFieldAccess tree) {
            node(tree.selected);
            result(tree, isJavaIntegral(tree.type) && isFieldRead(tree) ? key(tree) : null);
        }

        @Override public void visitIndexed(JCArrayAccess tree) {
            node(tree.indexed);
            node(tree.index);
            result(tree, tree instanceof JmlBBArrayAccess aa && isJavaIntegral(tree.type) && isJavaArrayAccess(aa) ? key(aa) : null);
        }

        @Override public void visitApply(JCMethodInvocation tree) {
            List<Object> args = new LinkedList<>();
            for (JCExpression a: tree.args) args.add(node(a));
            if (bitsToFpMethod(tree) != null && args.get(0) != null) {
                // the argument of a natively translated intBitsToFloat or longBitsToDouble is a bit pattern
                parent.putIfAbsent(args.get(0), args.get(0));
                seeds.add(args.get(0));
                result(tree, null);
                return;
            }
            String bits = bitPatternMethod(tree);
            if (bits != null) {
                // Solvers time out relating a bit pattern held as an Int to its float or double value, even for
                // bv2nat(int2bv(i)): a natively translated bit pattern is a bit-vector
                parent.putIfAbsent(tree, tree);
                seeds.add(tree);
                result(tree, tree);
                return;
            }
            String fn = fnKey(tree);
            if (fn != null && !(tree instanceof JmlBBFieldAssignment) && !(tree instanceof JmlBBArrayAssignment) && !(tree instanceof JmlBBArray2DHavoc)) {
                // each integer argument and result position of a function is a node, so the function has one signature
                for (int i = 0; i < tree.args.size(); i++) {
                    if (!isJavaIntegral(tree.args.get(i).type)) continue;
                    parent.putIfAbsent(fn + "#" + i, fn + "#" + i);
                    union(fn + "#" + i, args.get(i));
                }
                if (isJavaIntegral(tree.type)) {
                    parent.putIfAbsent(tree, tree);
                    union(tree, fn + "#r");
                    result(tree, tree);
                    return;
                }
                result(tree, null);
                return;
            }
            if (tree instanceof JmlBBFieldAssignment) {
                // newfield == store(oldfield, o, value)
                union(key(tree.args.get(0)), key(tree.args.get(1)));
                for (int k = 3; k < tree.args.size(); k += 2) {
                    if (isJavaIntegral(tree.args.get(k).type)) union(key(tree.args.get(0)), args.get(k));
                }
            } else if (tree instanceof JmlBBArrayAssignment && tree.args.size() == 5) {
                // newarrs == store(oldarrs, a, store(oldarrs[a], index, value))
                union(key(tree.args.get(0)), key(tree.args.get(1)));
                if (isJavaIntegral(tree.args.get(4).type)) union(key(tree.args.get(0)), args.get(4));
            } else if (tree instanceof JmlBBArrayAssignment && tree.args.size() <= 3) {
                union(key(tree.args.get(0)), key(tree.args.get(1)));
            } else if (tree instanceof JmlBBArray2DHavoc) {
                union(key(tree.args.get(1)), key(tree.args.get(2)));
            }
            result(tree, null);
        }

        /** The name of the Float or Double method (intBitsToFloat or longBitsToDouble) from a bit pattern that tree
         *  calls and that fpPredicate translates natively (with useFP), or null */
        /*@nullable*/ String bitsToFpMethod(JCMethodInvocation tree) {
            if (!useFP || !(tree.meth instanceof JCIdent mid) || !(mid.sym instanceof Symbol.MethodSymbol ms) || !ms.isStatic() || tree.args.size() != 1) return null;
            String owner = ms.owner.getQualifiedName().toString();
            String n = ms.name.toString();
            return (owner.equals("java.lang.Float") && n.equals("intBitsToFloat")) || (owner.equals("java.lang.Double") && n.equals("longBitsToDouble")) ? n : null;
        }

        /** The name of the Float or Double method returning a bit pattern that tree calls and that is translated
         *  natively, or null */
        private /*@nullable*/ String bitPatternMethod(JCMethodInvocation tree) {
            if (!(tree.meth instanceof JCIdent mid) || !(mid.sym instanceof Symbol.MethodSymbol ms0)) return null;
            // as fpCallee resolves it: a logical function stands for the method only if that is translated natively
            Symbol.MethodSymbol orig = treeutils.calleeOriginals.get(ms0);
            Symbol.MethodSymbol ms = orig != null && orig.params().size() == tree.args.size() && isNativeFpMethod(orig) ? orig : ms0;
            if (!ms.isStatic() || tree.args.size() != 1) return null;
            String owner = ms.owner.getQualifiedName().toString();
            if (!owner.equals("java.lang.Float") && !owner.equals("java.lang.Double")) return null;
            String n = ms.name.toString();
            // the methods fpPredicate (with useFP) or FpRealModel.method translate natively
            return switch (n) {
                case "floatToRawIntBits", "doubleToRawLongBits" -> n;
                case "floatToIntBits", "doubleToLongBits" -> useFP ? n : null;
                default -> null;
            };
        }

        @Override public void visitJmlMethodInvocation(JmlMethodInvocation tree) {
            if (tree.kind == null && wrappingMul(tree) != null) {
                // Java multiplication as the adder writes it for Int: arithmetic on its operands' group
                Object l = node(tree.args.get(0)), r = node(tree.args.get(1));
                boolean ok = tree.name.endsWith("ok#|");
                if (!ok) parent.putIfAbsent(tree, tree);
                union(ok ? l : tree, ok ? r : l);
                union(ok ? l : tree, r);
                result(tree, ok ? null : tree);
                return;
            }
            super.visitJmlMethodInvocation(tree);
            result(tree, null);
        }

        @Override public void visitJmlQuantifiedExpr(JmlQuantifiedExpr tree) {
            // The variables of \sum, \product and \num_of stay Int (recursiveQuantifier); others are ordinary nodes
            String kw = tree.kind.keyword();
            if (kw.equals(QuantifiedExpressions.qsumID) || kw.equals(QuantifiedExpressions.qproductID) || kw.equals(QuantifiedExpressions.qnumofID)) {
                for (JCVariableDecl d: tree.decls) bound.add(d.name);
            }
            node(tree.range);
            node(tree.value);
            if (tree.triggers != null) for (JCExpression tr: tree.triggers) node(tr);
            result(tree, null);
        }

        @Override public void visitLetExpr(LetExpr tree) {
            for (JCStatement st: tree.defs) {
                if (st instanceof JCVariableDecl d) {
                    Object v = node(d.init);
                    if (isJavaIntegral(d.type)) union(key(d), v);
                }
            }
            Object v = node(tree.expr);
            if (isJavaIntegral(tree.type)) {
                parent.putIfAbsent(tree, tree);
                union(tree, v);
                result(tree, tree);
            } else {
                result(tree, null);
            }
        }
    }

    /** Each SSA incarnation's one definition (a declaration's initializer), by name, so that a
     *  temporary holding a constant counts as that constant (#1391) */
    private final Map<Name, JCExpression> definitions = new HashMap<>();

    private void collectDefinitions(BasicProgram program) {
        definitions.clear();
        for (BasicProgram.BasicBlock b: program.blocks()) {
            for (JCStatement st: b.statements()) {
                // An assumed equality is not a definition: it may hold only on the path through its block
                if (st instanceof JCVariableDecl d && d.init != null) definitions.put(d.name, d.init);
            }
        }
    }

    private /*@nullable*/ JCExpression definition(JCIdent id) {
        return definitions.get(id.name);
    }

    /** [x] & [c], [x] | [c] or [x] ^ [c] in mathematical integers, exact for two's-complement integers of any width
     *  (#1391). x & c is the sum, over each run of one bits [lo,hi) of c, of (x mod 2^hi) - (x mod 2^lo); a negative c's
     *  top run is unbounded, and its x mod 2^hi is x itself. Then x | c = x + c - (x & c) and x ^ c = x + c - 2(x & c). */
    private IExpr bitwiseWithConstant(JCTree.Tag op, IExpr x, long c) {
        List<IExpr> terms = new LinkedList<>();
        int i = 0;
        while (i < 64) {
            if (((c >>> i) & 1) == 0) { i++; continue; }
            int lo = i;
            while (i < 64 && ((c >>> i) & 1) != 0) i++;
            IExpr hi = i == 64 ? x : F.fcn(F.symbol("mod"), x, powToNumeral(i));
            terms.add(lo == 0 ? hi : F.fcn(F.symbol("-"), hi, F.fcn(F.symbol("mod"), x, powToNumeral(lo))));
        }
        IExpr and = terms.isEmpty() ? F.numeral(0) : terms.size() == 1 ? terms.get(0) : F.fcn(F.symbol("+"), terms);
        return switch (op) {
            case BITAND -> and;
            case BITOR -> F.fcn(F.symbol("-"), F.fcn(F.symbol("+"), x, numeral(c)), and);
            default -> F.fcn(F.symbol("-"), F.fcn(F.symbol("+"), x, numeral(c)), F.fcn(F.symbol("*"), F.numeral(2), and));
        };
    }

    /** The value of a shift distance that is a literal, possibly negated or cast; null otherwise */
    private /*@nullable*/ Long literalShiftDistance(JCExpression e) {
        return BitwiseInt.constantValue(e, this::definition);
    }

    /** A shift by a literal distance in mathematical integers. An int or long lhs follows Java: the distance
     *  is masked and the result wraps (#1139); a \bigint lhs does neither, and a negative distance reverses
     *  the shift. */
    private IExpr shiftByLiteral(JCTree.Tag op, Type lhsType, IExpr lhs, long dist) {
        TypeTag tag = lhsType.getTag();
        int width = tag == TypeTag.INT ? 32 : tag == TypeTag.LONG ? 64 : 0;
        if (width != 0) dist &= width - 1;
        if (dist == 0) return lhs;
        if (dist < 0) { // only for \bigint
            op = op == JCTree.Tag.SL ? JCTree.Tag.SR : JCTree.Tag.SL;
            dist = -dist;
        }
        IExpr pow = powToNumeral((int)dist); // FIXME - a \bigint distance beyond int range
        switch (op) {
            case SL: {
                IExpr v = F.fcn(F.symbol("*"), lhs, pow);
                if (width == 0) return v;
                // ((v + 2^(w-1)) mod 2^w) - 2^(w-1)
                IExpr half = powToNumeral(width - 1);
                return F.fcn(F.symbol("-"), F.fcn(F.symbol("mod"), F.fcn(F.symbol("+"), v, half), powToNumeral(width)), half);
            }
            case SR:
                return F.fcn(F.symbol("div"), lhs, pow); // div by a positive divisor rounds down, as >> does
            default: // USR
                if (width == 0) return F.fcn(F.symbol("div"), lhs, pow); // lhs >= 0 is asserted
                return F.fcn(iteSym, F.fcn(F.symbol(">="), lhs, F.numeral(0)),
                        F.fcn(F.symbol("div"), lhs, pow),
                        F.fcn(F.symbol("div"), F.fcn(F.symbol("+"), lhs, powToNumeral(width)), pow));
        }
    }

    @Override
    public void visitTypeCast(JCTypeCast tree) {
        TypeTag tagr = tree.type.getTag();
        TypeTag tage = tree.expr.type.getTag();
        result = convertExpr(tree.expr);
        boolean exprIsPrim = utils.isJavaOrJmlPrimitiveType(tree.expr.type);
        boolean treeIsPrim = utils.isJavaOrJmlPrimitiveType(tree.type);
        //System.out.println("TYPECAST " + tree.expr.type + " TO " + tree.type + " " + exprIsPrim + " " + treeIsPrim + " " + tree.expr.getClass() + " " + tree.expr);
        Number value = null;
        if (tree.expr instanceof JCLiteral lit) {
            if (lit.getValue() instanceof Number) {
                if (useFP && isFloating(tagr)) {
                    result = makeFPValue((Number)lit.getValue(), tagr);
                    return;
                }
                if (isFloating(tagr)) { // the value Java's cast gives
                    Number n = (Number)lit.getValue();
                    boolean fromFP = n instanceof Double || n instanceof Float;
                    result = fpr.literal(tagr == TypeTag.FLOAT ? (fromFP ? n.floatValue() : (float)n.longValue()) : (fromFP ? n.doubleValue() : (double)n.longValue()));
                    return;
                }
                if (tagr == TypeTag.DOUBLE || tagr == TypeTag.FLOAT || ((tagr == TypeTag.NONE || tagr == TypeTag.UNKNOWN) && tree.type.tsym == REAL)) {
                    double d = ((Number)lit.getValue()).doubleValue();
                    result = makeRealValue(d);
                    return;
                }
            }
            if (tree.type.tsym == BIGINT) {
                var v = lit.getValue();
                long k;
                if (v instanceof Number n) {
                    k = n.longValue();
                } else if (v instanceof Character c) {
                    k = (char)c;
                } else {
                    k = 0;
                    // FIXME - unexpected kind of literal
                }
                if (useBV) {
                    String s = String.format("%08x", k); // Since k is a long, negative numbers are padded out with f's to a long length
                    result = F.hex(s);
                } else {
                    result = numeral(k);
                }
                return;
            }    
        }
        if (result instanceof Numeral) {
            if (tree.type.tsym == REAL) {
                if (tree.expr.type.tsym == REAL) return;
                java.math.BigInteger b = ((Numeral)result).value();
                double d = b.doubleValue(); // FIXME - this may not be in range
                result = makeRealValue(d);
                return;
            }
        }
        if (treeIsPrim == exprIsPrim) {
            if (jmltypes.isJmlType(tree.type)) { 
                if (jmltypes.isJmlType(tree.expr.type)) { 
                    if (tree.type.tsym == REAL) {
                        if ( tree.expr.type.tsym == REAL) {
                            // \real to \real -- OK
                        } else if (tree.expr.type.tsym == BIGINT) {
                                // \bigint to \real
                                result = F.fcn(F.symbol("to_real"), result);
                        } else {
                            // FIXME - error
                        }
                    } else if (tree.type.tsym == BIGINT) {
                        if ( tree.expr.type.tsym == REAL) {
                            // \real to \bigint
                            result = F.fcn(F.symbol("toward_zero"), result);
                        } else if (tree.expr.type.tsym == BIGINT) {
                                // \bigint to \bigint -- OK
                        } else {
                            // FIXME - error
                        }
                    } else {
                        // FIXME - error
                    }
                    
                } else if (treeutils.isIntegral(tage)) {
                    if ( tree.type.tsym == REAL) {
                        // int to \real
                        result = F.fcn(F.symbol("to_real"), result);
                    } else if (tree.type.tsym == BIGINT) {
                        // int to \bigint -- OK
                    } else {
                        // FIXME - error
                    }
                } else {
                    result = useFP ? fpToReal(tage, result) : fpr.toReal(result); // float/double to \real or \bigint
                    if (tree.type.tsym == REAL) {
                        // float/double to \real -- OK
                    } else if (tree.type.tsym == BIGINT) {
                        // float/double to \bigint
                        addReal(); // toward_zero is defined when reals are used (#1298)
                        result = F.fcn(F.symbol("toward_zero"), result);
                    } else {
                        // FIXME - error
                    }
                }
            } else if (jmltypes.isJmlType(tree.expr.type)) { 
                if (treeutils.isIntegral(tagr)) {
                    if (tree.expr.type.tsym == REAL) {
                        // \real to an integral type: as Java converts a double (#1018)
                        result = realToIntegral(tagr, result);
                    } else if (tree.expr.type.tsym == BIGINT) {
                        // \bigint to an integral type: narrowed as Java narrows a long (#1018); whether an out-of-range
                        // value is reported depends on the arithmetic mode and is checked in JmlAssertionAdder
                        if (!useBV) result = narrowInt(tagr, result);
                    } else {
                        // FIXME - error
                    }
                } else {
                    if (tree.expr.type.tsym == REAL) {
                        // \real to float/double -- OK
                        result = useFP ? realToFP(tagr, result) : fpr.fromReal(result);
                    } else if (tree.expr.type.tsym == BIGINT) {
                        // \bigint to float/double -- FIXME
                        result = F.fcn(F.symbol("to_real"), result);
                        result = useFP ? realToFP(tagr, result) : fpr.fromReal(result);
                    } else {
                        // FIXME - error
                    }
                }
            } else if (!treeIsPrim) {
                // This is a cast from reference type to reference type, we can ignore it
            } else if (tree.expr instanceof JCLiteral) {
                // Cast from one primitive literal to a another primitive type
                // Note that in SMT there is only Int and Real types (or bit-value types)
                // any restrictions on the range of a value must already be stated using assertions 
                Object v = ((JCLiteral)tree.expr).getValue();
                if (tage == tagr) {
                    // OK -- no change in type
                } else if (treeutils.isIntegral(tage) && treeutils.isIntegral(tagr)) {
                    // Both are integral
                	if (useBV && tage != tagr) {
                	    result = castBV(tagr, tage, result);
                   	} else if (!fitsIn(tage, tagr)) {
                   	    result = narrowInt(tagr, result);
                   	}
                } else if (!treeutils.isIntegral(tage) && !treeutils.isIntegral(tagr)) {
                    // Both are floating point
                    // OK -- no change in SMT type
                    if (useFP && tage != tagr) result = makeFPValue((Number)v, tagr);
                    else if (tage != tagr) result = fpr.literal(tagr == TypeTag.FLOAT ? ((Number)v).floatValue() : ((Number)v).doubleValue());
                } else if (treeutils.isIntegral(tage)) {
                    // integral to real literal
                    java.math.BigInteger val = ((IExpr.INumeral)result).value();
                    result = useFP ? makeFPValue(val.longValue(), tagr) : fpr.literal(tagr == TypeTag.FLOAT ? (float)val.longValue() : (double)val.longValue());
                } else if (!treeutils.isIntegral(tage)) {
                    // float or double literal to an integral type: folded as Java converts it (JLS 5.1.3)
                    double d = ((Number)v).doubleValue();
                    long k = switch (tagr) {
                        case LONG -> (long)d;
                        case SHORT -> (short)(int)d;
                        case CHAR -> (char)(int)d;
                        case BYTE -> (byte)(int)d;
                        default -> (int)d;
                    };
                    result = integralConstant(tagr, k);
                } else if (tagr.ordinal() == TypeTag.DOUBLE.ordinal() || tagr.ordinal() == TypeTag.FLOAT.ordinal()) {
                    // Cast to real FIXME - already done?
                    Double d = Double.valueOf(v.toString());
                    result = fpr.literal(d.doubleValue());
                }
            } else {
                // cast from primitive to primitive for an expression
                boolean argIsInt = treeutils.isIntegral(tage);
                boolean resultIsInt = treeutils.isIntegral(tagr);
                if (useFP && (isFloating(tage) || isFloating(tagr))) {
                    result = !resultIsInt ? toFP(tagr, tage, result) : fpToIntegral(tagr, tage, result);
                } else if (isFloating(tage) || isFloating(tagr)) {
                    // float and double have the same values (no rounding in this model)
                    if (argIsInt) result = fpr.fromIntegral(tage, result);
                    else if (resultIsInt) result = fpr.toIntegral(tagr, result);
                } else if (argIsInt && !resultIsInt) {
                    // Requires int and real logic
                    // integral to real
                    result = F.fcn(F.symbol("to_real"), result);
                } else if (!argIsInt && resultIsInt) {
                    // Requires int and real logic
                    // float or double to an integral type, as Java converts it (#1018)
                    result = realToIntegral(tagr, result);
                } else if (argIsInt && resultIsInt) {
                    if (tage != tagr) {
                        int be = bits(tage);
                        int br = bits(tagr);
                        if (useBV) {
                            result = castBV(tagr, tage, result);
                        } else if (!fitsIn(tage, tagr)) {
                            result = narrowInt(tagr, result);
                        }
                    }

                } else {
                    // no change in result
                }
            }
        } else if (!treeIsPrim) {
            Utils.debugOut().println("TYPECAST-A " + tree.expr.type + " TO " + tree.type + " " + exprIsPrim + " " + treeIsPrim);
            // Cast from primitive to object
        	utils.error(tree,"jml.internal","Do not expect casts to reference type in expressions: " + JmlPretty.write(tree));
        } else {
            // unboxing cast from object to primitive
            Utils.debugOut().println("TYPECAST " + tree.expr.type + " TO " + tree.type + " " + exprIsPrim + " " + treeIsPrim);
        	utils.error(tree,"jml.internal","Do not expect casts from reference type in expressions: " + tage + " -> " + tagr + " in " + JmlPretty.write(tree));
            TypeTag tag = tree.type.getTag();
            switch (tag) {
                case INT:
                case LONG:
                case SHORT:
                case BYTE:
                case CHAR:
                case DOUBLE:
                case FLOAT:
                case BOOLEAN:
                    // FIXME - should this ever happen?
                    break;
                default:
                	utils.error(tree,"jml.internal","Unknown type tag in translating an unboxing cast: " + tag + " " + JmlPretty.write(tree));
                    
            }
        }
    }
    
    public IExpr castBV(TypeTag resulttag, TypeTag exprtag, IExpr expr) {
        int be = bits(exprtag);
        int br = bits(resulttag);
        if (be > br) {
            if (br == 0) Utils.stop();
            List<IIndex> args = new LinkedList<>();
            args.add(F.numeral(br-1));
            args.add(F.numeral(0));
            return F.fcn(F.id(F.symbol("extract"),args),expr);
        } else if (be < br) {
            List<IIndex> args = new LinkedList<>();
            args.add(F.numeral(br-be));
            // char is unsigned, so it is widened with zeros (#1018)
            return F.fcn(F.id(F.symbol(exprtag == TypeTag.CHAR ? "zero_extend" : "sign_extend"),args),expr);
        } else {
            return expr;
        }
    }
    
    /** Whether every value of the integral type 'from' is a value of the integral type 'to' (char is unsigned,
     * so it neither contains nor is contained in byte or short) */
    public boolean fitsIn(TypeTag from, TypeTag to) {
        if (from == to || to == TypeTag.LONG) return true;
        switch (from) {
            case BYTE:  return to == TypeTag.SHORT || to == TypeTag.INT;
            case SHORT: case CHAR: return to == TypeTag.INT;
            default: return false;
        }
    }

    /** The real value r converted to the integral type 'to' as Java converts a double (JLS 5.1.3): rounded toward
     * zero; for long, clamped to the long range; for every other type, clamped to the int range and then, for
     * short, char and byte, narrowed from int (#1018) */
    public IExpr realToIntegral(TypeTag to, IExpr r) {
        IExpr x = F.fcn(F.symbol("toward_zero"), r);
        if (useBV) return x;
        if (to == TypeTag.LONG) return F.fcn(F.symbol("|#clamp64#|"), x);
        x = F.fcn(F.symbol("|#clamp32#|"), x);
        return to == TypeTag.INT ? x : narrowInt(to, x);
    }

    // Translation of float and double with the SMT FloatingPoint theory (useFP)

    protected boolean isFloating(TypeTag t) {
        return t == TypeTag.FLOAT || t == TypeTag.DOUBLE;
    }

    /** The indexed identifier (_ name eb sb) for the FloatingPoint sort of float or double */
    protected IExpr.IIdentifier fpId(String name, TypeTag t) {
        List<IIndex> indices = new LinkedList<>();
        indices.add(F.numeral(t == TypeTag.FLOAT ? 8 : 11));
        indices.add(F.numeral(t == TypeTag.FLOAT ? 24 : 53));
        return F.id(F.symbol(name), indices);
    }

    /** The value e of the integral, float or double type 'from' converted to float or double 'to', as Java converts
     * it (rounding to nearest, ties to even) */
    protected IExpr toFP(TypeTag to, TypeTag from, IExpr e) {
        if (from == to) return e;
        IExpr rne = F.symbol("RNE");
        if (isFloating(from)) return F.fcn(fpId("to_fp", to), rne, e);
        if (!useBV) {
            // Via a bit-vector, which is exact since the value is in the range of its type: solvers do much better
            // with this than with rounding a symbolic real (to_fp of to_real)
            IExpr r = F.fcn(F.symbol("to_real"), e);
            e = F.fcn(fpId(from == TypeTag.CHAR ? "to_fp_unsigned" : "to_fp", to), rne, intToBV(bits(from), e));
            groundFPs.add(new GroundFP(to, r, e, false));
            return e;
        }
        return F.fcn(fpId(from == TypeTag.CHAR ? "to_fp_unsigned" : "to_fp", to), rne, e);
    }

    /** The real r rounded to float or double 'to'. z3 times out on to_fp of a symbolic real, so for z3 this is a
     * declared function, known to be monotonic and to have the right value on the reals of groundFPs (#1345) */
    protected IExpr realToFP(TypeTag to, IExpr r) {
        String prover = JmlOption.PROVER.value(context);
        if (!quantOK || (prover != null && !prover.startsWith("z3"))) return F.fcn(fpId("to_fp", to), F.symbol("RNE"), r);
        String fcn = fpRoundName(to);
        int k = to == TypeTag.FLOAT ? 0 : 1;
        if (!fpRoundDeclared[k]) {
            fpRoundDeclared[k] = true;
            startCommands.add(command(smt, "(declare-fun " + fcn + " (Real) " + (k == 0 ? "Float32" : "Float64") + ")"));
            startCommands.add(command(smt, "(assert (forall ((a Real) (b Real)) (! (=> (<= a b) (fp.leq (" + fcn + " a) (" + fcn + " b))) :pattern ((" + fcn + " a) (" + fcn + " b)))))"));
        }
        return F.fcn(F.symbol(fcn), r);
    }

    /** The function that rounds a real to float or double (type t) */
    protected String fpRoundName(TypeTag t) {
        return t == TypeTag.FLOAT ? "|#realToFloat#|" : "|#realToDouble#|";
    }

    /** The real value of e, of float or double type t; unspecified (but a real) if e is NaN or infinite */
    protected IExpr fpToReal(TypeTag t, IExpr e) {
        IExpr r = F.fcn(F.symbol("fp.to_real"), e);
        groundFPs.add(new GroundFP(t, r, e, true));
        return r;
    }

    /** The SMT Real for the finite value v, exactly */
    protected IExpr realConstant(double v) {
        String s = new java.math.BigDecimal(Math.abs(v)).toPlainString();
        if (!s.contains(".")) s += ".0";
        return v < 0 ? F.fcn(negSym, F.decimal(s)) : F.decimal(s);
    }

    /** Asserts the values of the rounding functions used in the script (see realToFP) on the reals of groundFPs, the
     * float and double constants, and the \real literals. Terms that mention bound variables are skipped. */
    protected void linkGroundFPs() {
        for (TypeTag t: new TypeTag[]{TypeTag.FLOAT, TypeTag.DOUBLE}) {
            if (!fpRoundDeclared[t == TypeTag.FLOAT ? 0 : 1]) continue;
            IExpr.ISymbol fcn = F.symbol(fpRoundName(t));
            Set<Double> constants = new java.util.TreeSet<>(fpConstants);
            constants.addAll(reals.keySet());
            constants.add(0.0);
            for (double v: constants) {
                if (!Double.isFinite(v) || (v == 0 && 1/v < 0)) continue; // the real zero rounds to positive zero
                commands.add(new C_assert(F.fcn(eqSym, F.fcn(fcn, realConstant(v)), makeFPValue(v, t))));
            }
            Set<String> done = new HashSet<>();
            for (GroundFP g: groundFPs) {
                if (g.t() != t || mentionsBound(g.real()) || !done.add(g.real().toString())) continue;
                IExpr e = g.value(), rounded = F.fcn(fcn, g.real());
                if (g.fromFP()) { // if e is finite; the real zero rounds to positive zero
                    IExpr notFinite = F.fcn(orSym, F.fcn(F.symbol("fp.isNaN"), e), F.fcn(F.symbol("fp.isInfinite"), e));
                    IExpr value = F.fcn(iteSym, F.fcn(F.symbol("fp.isZero"), e), makeFPValue(0.0, t), e);
                    commands.add(new C_assert(F.fcn(orSym, notFinite, F.fcn(eqSym, rounded, value))));
                } else {
                    commands.add(new C_assert(F.fcn(eqSym, rounded, e)));
                }
            }
        }
    }

    /** The float or double e (of type 'from') converted to the integral type 'to' as Java converts it (JLS 5.1.3):
     * NaN to 0; otherwise rounded toward zero and clamped to the long range (for long) or else the int range,
     * then for short, char and byte narrowed from int */
    protected IExpr fpToIntegral(TypeTag to, TypeTag from, IExpr e) {
        boolean isLong = to == TypeTag.LONG;
        IExpr r;
        if (useBV) {
            int w = isLong ? 64 : 32;
            IExpr zero = F.hex(isLong ? "0000000000000000" : "00000000");
            IExpr max = F.hex(isLong ? "7fffffffffffffff" : "7fffffff");
            IExpr min = F.hex(isLong ? "8000000000000000" : "80000000");
            IExpr bound = makeFPValue(isLong ? 0x1p63 : 0x1p31, from); // exact in float and double
            IExpr negbound = makeFPValue(isLong ? -0x1p63 : -0x1p31, from);
            List<IIndex> wi = new LinkedList<>();
            wi.add(F.numeral(w));
            r = F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), e), zero,
                    F.fcn(iteSym, F.fcn(F.symbol("fp.geq"), e, bound), max,
                    F.fcn(iteSym, F.fcn(F.symbol("fp.leq"), e, negbound), min,
                    F.fcn(F.id(F.symbol("fp.to_sbv"), wi), F.symbol("RTZ"), e))));
            return isLong || to == TypeTag.INT ? r : castBV(to, TypeTag.INT, r);
        } else {
            addReal(); // toward_zero is defined when reals are used
            IExpr max = F.symbol(isLong ? "|#max64#|" : "|#max32#|");
            IExpr min = F.symbol(isLong ? "|#min64#|" : "|#min32#|");
            r = F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), e), zero,
                    F.fcn(iteSym, F.fcn(F.symbol("fp.isInfinite"), e),
                            F.fcn(iteSym, F.fcn(F.symbol("fp.isPositive"), e), max, min),
                            realToIntegral(isLong ? TypeTag.LONG : TypeTag.INT, fpToReal(from, e))));
            return isLong || to == TypeTag.INT ? r : narrowInt(to, r);
        }
    }

    /** Maps (float or double type, bit pattern) to the SMT constant for that value */
    protected Map<String,ISymbol> fpValues = new HashMap<>();

    /** The values of the float and double constants in fpValues */
    protected Set<Double> fpConstants = new HashSet<>();

    /** The SMT constant for the Java value n (e.g. of a literal) converted to float or double 't' */
    protected ISymbol makeFPValue(Number n, TypeTag t) {
        boolean fromFP = n instanceof Double || n instanceof Float;
        String text;
        long bits;
        int eb, sb;
        if (t == TypeTag.FLOAT) {
            float f = fromFP ? n.floatValue() : (float)n.longValue();
            text = f + "f";
            bits = Float.floatToRawIntBits(f) & 0xffffffffL;
            eb = 8; sb = 24;
        } else {
            double d = fromFP ? n.doubleValue() : (double)n.longValue();
            text = d + "d";
            bits = Double.doubleToRawLongBits(d);
            eb = 11; sb = 53;
        }
        String key = t + ":" + bits;
        ISymbol sym = fpValues.get(key);
        if (sym == null) {
            sym = F.symbol("|#" + text + "#|");
            fpValues.put(key, sym);
            fpConstants.add(t == TypeTag.FLOAT ? (double)Float.intBitsToFloat((int)bits) : Double.longBitsToDouble(bits));
            int total = eb + sb;
            String b = String.format("%" + total + "s", Long.toBinaryString(bits)).replace(' ', '0');
            IExpr value = F.fcn(F.symbol("fp"), F.binary(b.substring(0,1)), F.binary(b.substring(1,1+eb)), F.binary(b.substring(1+eb)));
            commands.add(new C_define_fun(sym, emptyDeclList, t == TypeTag.FLOAT ? float32Sort : float64Sort, value));
        }
        return sym;
    }

    /** The --fpreal translation of a binary operation on float or double values (at least one operand is float or
     * double; an integral operand is converted exactly), or null if the operation is not arithmetic or a comparison */
    protected /*@ nullable */ IExpr fprBinary(JCBinary tree, IExpr lhs, IExpr rhs) {
        TypeTag tl = tree.lhs.type.getTag();
        TypeTag tr = tree.rhs.type.getTag();
        if (!isFloating(tl)) lhs = fpr.fromIntegral(tl, lhs);
        if (!isFloating(tr)) rhs = fpr.fromIntegral(tr, rhs);
        return fpr.binary(tree.getTag(), treeutils.isIEEEOperator(tree.operator), lhs, rhs);
    }

    /** The translation of a binary operation on float or double values (at least one operand is float or double) */
    protected IExpr fpBinary(JCBinary tree, IExpr lhs, IExpr rhs) {
        TypeTag tl = tree.lhs.type.getTag();
        TypeTag tr = tree.rhs.type.getTag();
        TypeTag t = tl == TypeTag.DOUBLE || tr == TypeTag.DOUBLE ? TypeTag.DOUBLE : TypeTag.FLOAT; // binary numeric promotion
        lhs = toFP(t, tl, lhs);
        rhs = toFP(t, tr, rhs);
        IExpr rne = F.symbol("RNE");
        boolean ieee = treeutils.isIEEEOperator(tree.operator);
        switch (tree.getTag()) {
            case EQ: return ieee ? F.fcn(F.symbol("fp.eq"), lhs, rhs) : F.fcn(eqSym, lhs, rhs);
            case NE: return ieee ? F.fcn(notSym, F.fcn(F.symbol("fp.eq"), lhs, rhs)) : F.fcn(distinctSym, lhs, rhs);
            case LT: return F.fcn(F.symbol("fp.lt"), lhs, rhs);
            case LE: return F.fcn(F.symbol("fp.leq"), lhs, rhs);
            case GT: return F.fcn(F.symbol("fp.gt"), lhs, rhs);
            case GE: return F.fcn(F.symbol("fp.geq"), lhs, rhs);
            case PLUS: return F.fcn(F.symbol("fp.add"), rne, lhs, rhs);
            case MINUS: return F.fcn(F.symbol("fp.sub"), rne, lhs, rhs);
            case MUL: return F.fcn(F.symbol("fp.mul"), rne, lhs, rhs);
            case DIV: return F.fcn(F.symbol("fp.div"), rne, lhs, rhs);
            case MOD: {
                // Java's % truncates the quotient (like C's fmod); fp.rem is the IEEE remainder, which rounds it to
                // nearest. They differ by |rhs| exactly when the IEEE remainder has the opposite sign to lhs, and
                // the sum is then exact.
                IExpr r = F.fcn(F.symbol("fp.rem"), lhs, rhs);
                IExpr absr = F.fcn(F.symbol("fp.abs"), rhs);
                IExpr zero = makeFPValue(0.0, t);
                return F.fcn(iteSym, F.fcn(andSym, F.fcn(F.symbol("fp.isNegative"), lhs), F.fcn(F.symbol("fp.gt"), r, zero)),
                        F.fcn(F.symbol("fp.sub"), rne, r, absr),
                        F.fcn(iteSym, F.fcn(andSym, F.fcn(F.symbol("fp.isPositive"), lhs), F.fcn(F.symbol("fp.lt"), r, zero)),
                                F.fcn(F.symbol("fp.add"), rne, r, absr),
                                r));
            }
            default:
                log.error("jml.internal","Don't know how to translate floating-point expression to SMTLIB: " + JmlPretty.write(tree));
                throw new RuntimeException();
        }
    }

    /** The FloatingPoint-theory translation of a call of one of the predicates of java.lang.Double or Float, or of
     * a java.lang.Math or StrictMath method on float or double, that the theory defines exactly; or null if msym is
     * not one */
    protected /*@ nullable */ IExpr fpPredicate(Symbol msym, List<IExpr> args) {
        if (!(msym instanceof Symbol.MethodSymbol ms) || !msym.isStatic()) return null;
        String owner = msym.owner.getQualifiedName().toString();
        if (owner.equals("java.lang.Math") || owner.equals("java.lang.StrictMath")) {
            for (var p: ms.params()) if (!isFloating(p.type.getTag())) return null;
            return fpMath(msym.name.toString(), args, owner.equals("java.lang.StrictMath"));
        }
        if (!owner.equals("java.lang.Double") && !owner.equals("java.lang.Float")) return null;
        if (args.size() == 1) {
            IExpr a = args.get(0);
            switch (msym.name.toString()) {
                case "isNaN": return F.fcn(F.symbol("fp.isNaN"), a);
                case "isInfinite": return F.fcn(F.symbol("fp.isInfinite"), a);
                case "isFinite": return F.fcn(notSym, F.fcn(orSym, F.fcn(F.symbol("fp.isNaN"), a), F.fcn(F.symbol("fp.isInfinite"), a)));
                case "isPositiveZero": return F.fcn(andSym, F.fcn(F.symbol("fp.isZero"), a), F.fcn(F.symbol("fp.isPositive"), a));
                case "isNegativeZero": return F.fcn(andSym, F.fcn(F.symbol("fp.isZero"), a), F.fcn(F.symbol("fp.isNegative"), a));
                case "intBitsToFloat": case "longBitsToDouble": {
                    TypeTag t = owner.equals("java.lang.Float") ? TypeTag.FLOAT : TypeTag.DOUBLE;
                    return F.fcn(fpId("to_fp", t), useBV ? a : intToBV(bits(t == TypeTag.FLOAT ? TypeTag.INT : TypeTag.LONG), a));
                }
                case "floatToRawIntBits": return fpBits(TypeTag.FLOAT, a);
                case "doubleToRawLongBits": return fpBits(TypeTag.DOUBLE, a);
                case "floatToIntBits": return F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), a), integralConstant(TypeTag.INT, 0x7fc00000), fpBits(TypeTag.FLOAT, a));
                case "doubleToLongBits": return F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), a), integralConstant(TypeTag.LONG, 0x7ff8000000000000L), fpBits(TypeTag.DOUBLE, a));
                default: return null;
            }
        } else if (args.size() == 2) {
            IExpr a = args.get(0), b = args.get(1);
            switch (msym.name.toString()) {
                case "identical": return F.fcn(eqSym, a, b);
                case "sum": return F.fcn(F.symbol("fp.add"), F.symbol("RNE"), a, b);
                case "min": case "max": return fpMath(msym.name.toString(), args, false);
                case "compare": {
                    // Java's total order: -0.0 below +0.0, NaN equal to itself and above everything else
                    IExpr lt = integralConstant(TypeTag.INT, -1), eq = integralConstant(TypeTag.INT, 0), gt = integralConstant(TypeTag.INT, 1);
                    IExpr nanA = F.fcn(F.symbol("fp.isNaN"), a), nanB = F.fcn(F.symbol("fp.isNaN"), b);
                    IExpr negA = F.fcn(F.symbol("fp.isNegative"), a), negB = F.fcn(F.symbol("fp.isNegative"), b);
                    return F.fcn(iteSym, nanA, F.fcn(iteSym, nanB, eq, gt),
                            F.fcn(iteSym, nanB, lt,
                            F.fcn(iteSym, F.fcn(F.symbol("fp.lt"), a, b), lt,
                            F.fcn(iteSym, F.fcn(F.symbol("fp.gt"), a, b), gt,
                            F.fcn(iteSym, F.fcn(eqSym, negA, negB), eq, F.fcn(iteSym, negA, lt, gt))))));
                }
                default: return null;
            }
        }
        return null;
    }

    /** The method of which sym is the logical function (with the same arguments), if that method is one of the
     * classification predicates or raw-bits methods of Float or Double; otherwise sym. A call of the logical function
     * (e.g. in a quantifier) is then translated exactly, as a direct call is (#1209); for the raw-bits methods this
     * also keeps every NaN from having the same bits (see fpBits, FpRealModel.rawBits). Not the Math methods: their
     * axioms, made exact, overwhelm the solver. */
    protected Symbol fpCallee(Symbol sym, List<IExpr> args) {
        Symbol.MethodSymbol orig = treeutils.calleeOriginals.get(sym);
        if (orig == null || orig.params().size() != args.size() || !isNativeFpMethod(orig)) return sym;
        return orig;
    }

    /** Whether m is one of the static classification predicates or raw-bits methods of Float or Double, which are
     * translated natively (fpPredicate, FpRealModel.method), so their specs make no axioms (#1248) */
    public static boolean isNativeFpMethod(Symbol.MethodSymbol m) {
        if (!m.isStatic()) return false;
        String owner = m.owner.getQualifiedName().toString();
        if (!owner.equals("java.lang.Float") && !owner.equals("java.lang.Double")) return false;
        return switch (m.name.toString()) {
            case "isNaN", "isInfinite", "isFinite", "isPositiveZero", "isNegativeZero",
                 "floatToRawIntBits", "doubleToRawLongBits" -> true;
            default -> false;
        };
    }

    /** The bit pattern of the float or double (type t) value e, as Double.doubleToRawLongBits and
     * Float.floatToRawIntBits give it. The theory has no such operation, so this is a declared function, defined as
     * a (right) inverse of to_fp from a bit-vector: that fixes the result except for NaN, which has many bit patterns
     * in Java but only one value in the theory. So that different NaNs need not have the same bits, the function
     * also takes an index unique to each occurrence; two occurrences on the same NaN are then unrelated (cf. #1047).
     * In integer (not bit-vector) mode, which solvers handle badly here, the result is a signed Int. */
    protected IExpr fpBits(TypeTag t, IExpr e) {
        boolean isFloat = t == TypeTag.FLOAT;
        int w = isFloat ? 32 : 64;
        String fcn = isFloat ? "|#floatBits#|" : "|#doubleBits#|";
        int k = isFloat ? 0 : 1;
        if (!fpBitsDeclared[k]) {
            fpBitsDeclared[k] = true;
            String fpSort = isFloat ? "Float32" : "Float64";
            String toFP = isFloat ? "(_ to_fp 8 24)" : "(_ to_fp 11 53)";
            String app = "(" + fcn + " x k)";
            String vars = "((x " + fpSort + ") (k Int))";
            if (useBV) {
                startCommands.add(command(smt, "(declare-fun " + fcn + " (" + fpSort + " Int) (_ BitVec " + w + "))"));
                if (quantOK) startCommands.add(command(smt, "(assert (forall " + vars + " (! (= (" + toFP + " " + app + ") x) :pattern (" + app + "))))"));
            } else {
                String big = isFloat ? "2147483648" : "9223372036854775808";
                String bv = "((_ " + intToBVName() + " " + w + ") " + app + ")";
                startCommands.add(command(smt, "(declare-fun " + fcn + " (" + fpSort + " Int) Int)"));
                if (quantOK) startCommands.add(command(smt, "(assert (forall " + vars + " (! (and (<= (- " + big + ") " + app + ") (< " + app + " " + big + ") (= (" + toFP + " " + bv + ") x)) :pattern (" + app + "))))"));
            }
        }
        return F.fcn(F.symbol(fcn), e, F.numeral(fpBitsCount++));
    }


    /** The name of the Int to bit-vector conversion: int_to_bv is the SMT-LIB 2.7 name, which strict cvc5 requires;
     * z3 before 4.13 knows only int2bv */
    protected String intToBVName() {
        String prover = JmlOption.PROVER.value(context);
        return prover != null && prover.startsWith("cvc") ? "int_to_bv" : "int2bv";
    }

    /** The Int e converted to a bit-vector of width w (modulo 2^w) */
    protected IExpr intToBV(int w, IExpr e) {
        List<IIndex> wi = new LinkedList<>();
        wi.add(F.numeral(w));
        return F.fcn(F.id(F.symbol(intToBVName()), wi), e);
    }

    /** The --fpreal translation of a call of the static method msym of java.lang.Double or Float, or of java.lang.Math
     * or StrictMath on float or double arguments, if the model defines it exactly; otherwise null */
    protected /*@ nullable */ IExpr fprMethod(Symbol msym, List<IExpr> args) {
        if (!(msym instanceof Symbol.MethodSymbol ms) || !msym.isStatic() || args.isEmpty()) return null;
        String owner = msym.owner.getQualifiedName().toString();
        if (owner.equals("java.lang.Math") || owner.equals("java.lang.StrictMath")) {
            for (var p: ms.params()) if (!isFloating(p.type.getTag())) return null;
        } else if (!owner.equals("java.lang.Double") && !owner.equals("java.lang.Float")) {
            return null;
        } else {
            for (var p: ms.params()) if (!isFloating(p.type.getTag())) return null;
        }
        return fpr.method(owner, msym.name.toString(), args);
    }

    /** The bit-vector shift distance d of a shift expression, masked as Java does to its low 5 (int) or 6 (long) bits */
    protected IExpr maskShiftDistance(JCBinary tree, IExpr d) {
        TypeTag t = tree.type.getTag();
        if (t != TypeTag.INT && t != TypeTag.LONG) return d;
        return F.fcn(F.symbol("bvand"), d, integralConstant(t, bits(t) - 1));
    }

    /** The SMT constant for the value k of the integral type t */
    protected IExpr integralConstant(TypeTag t, long k) {
        if (!useBV) return numeral(k);
        int digits = bits(t)/4;
        String hex = String.format("%016x", k);
        return F.hex(hex.substring(16 - digits));
    }

    /** The translation of the java.lang.Math method 'name' on float or double arguments, for those methods whose
     * Java definition is an IEEE operation (correctly rounded, so the same as the theory's); or null. 'strict' says
     * that the method is StrictMath's, which matters only for copySign. */
    protected /*@ nullable */ IExpr fpMath(String name, List<IExpr> args, boolean strict) {
        if (args.isEmpty()) return null; // e.g. random()
        IExpr a = args.get(0);
        switch (args.size()) {
            case 1:
                switch (name) {
                    case "abs": return F.fcn(F.symbol("fp.abs"), a);
                    case "sqrt": return F.fcn(F.symbol("fp.sqrt"), F.symbol("RNE"), a);
                    case "floor": return F.fcn(F.symbol("fp.roundToIntegral"), F.symbol("RTN"), a);
                    case "ceil": return F.fcn(F.symbol("fp.roundToIntegral"), F.symbol("RTP"), a);
                    case "rint": return F.fcn(F.symbol("fp.roundToIntegral"), F.symbol("RNE"), a);
                    default: return null;
                }
            case 2: {
                IExpr b = args.get(1);
                switch (name) {
                    case "copySign": // fp.isNegative is false for NaN
                        IExpr neg = F.fcn(F.symbol("fp.isNegative"), b);
                        if (!strict) neg = F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), b), nanSign(), neg);
                        return F.fcn(iteSym, neg,
                                F.fcn(F.symbol("fp.neg"), F.fcn(F.symbol("fp.abs"), a)), F.fcn(F.symbol("fp.abs"), a));
                    case "min": case "max": {
                        // NaN if either is NaN; -0.0 is less than +0.0 (the theory leaves fp.min/fp.max of zeros of
                        // opposite signs unspecified)
                        boolean min = name.equals("min");
                        IExpr less = F.fcn(F.symbol(min ? "fp.lt" : "fp.gt"), a, b);
                        IExpr more = F.fcn(F.symbol(min ? "fp.lt" : "fp.gt"), b, a);
                        IExpr aSign = F.fcn(F.symbol(min ? "fp.isNegative" : "fp.isPositive"), a);
                        return F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), a), a,
                                F.fcn(iteSym, F.fcn(F.symbol("fp.isNaN"), b), b,
                                F.fcn(iteSym, less, a, F.fcn(iteSym, more, b, F.fcn(iteSym, aSign, a, b)))));
                    }
                    default: return null;
                }
            }
            case 3:
                return name.equals("fma") ? F.fcn(F.symbol("fp.fma"), F.symbol("RNE"), a, args.get(1), args.get(2)) : null;
            default:
                return null;
        }
    }

    /** Whether Math.copySign takes a NaN sign argument as negative: Java leaves that open, except that
     * StrictMath.copySign takes every NaN as positive (#1360). The solver's one NaN stands for many in Java, so each
     * occurrence of copySign has its own unspecified value, as in fpBits. (Two calls with equal magnitudes and NaN
     * signs still have equal results, because each is also equated to copySign's logical function.) */
    protected IExpr nanSign() {
        if (!nanSignDeclared) {
            nanSignDeclared = true;
            startCommands.add(command(smt, "(declare-fun |#nanSign#| (Int) Bool)"));
        }
        return F.fcn(F.symbol("|#nanSign#|"), F.numeral(nanSignCount++));
    }

    /** The value x narrowed to the integral type 'to', as Java's narrowing conversion does: x modulo 2^n,
     * in the range of the type (signed, except for char) */
    public IExpr narrowInt(TypeTag to, IExpr x) {
        switch (to) {
            case LONG:  return F.fcn(F.symbol("|#trunc64s#|"), x);
            case INT:   return F.fcn(F.symbol("|#trunc32s#|"), x);
            case SHORT: return F.fcn(F.symbol("|#trunc16s#|"), x);
            case CHAR:  return F.fcn(F.symbol("|#trunc16u#|"), x);
            case BYTE:  return F.fcn(F.symbol("|#trunc8s#|"), x);
            default:    return x;
        }
    }

    public int bits(TypeTag tag) {
    	switch (tag) {
    	case BYTE: return 8;
    	case INT: return 32;
        case SHORT: return 16;
        case CHAR: return 16;
    	case LONG: return 64;
    	case FLOAT: return 32;
    	case DOUBLE: return 64;
    	default: return 0;
    	}
    }

    @Override
    public void visitTypeTest(JCInstanceOf tree) {
        addType(tree.pattern.type); // FIXME - review this
        IExpr e = convertExpr(tree.expr);
        // instanceof is always false if the argument is null
        // and javaTypeOf is not defined for null arguments
        IExpr r1 = makeNotNull(e);
        IExpr r2 = makeInstanceof(e, tree.pattern.type);
        result = F.fcn(andSym, r1, r2);
    }
    
    public IExpr makeNot(IExpr e) {
        return F.fcn(notSym,e);
    }
    
    public IExpr makeNotNull(IExpr e) {
        return F.fcn(distinctSym, e, nullSym);
    }
    
    public IExpr makeInstanceof(IExpr e, Type t) {
        return F.fcn(F.symbol(JAVASUBTYPE),
                F.fcn(F.symbol("javaTypeOf"), e),
                javaTypeSymbol(t));
    }
    
    public IExpr numeral(long v) {
        if (v >= 0) return F.numeral(v);
        else return F.fcn(F.symbol("-"), F.numeral(Long.toString(v).substring(1)));
    }
    
    public IExpr makeTypeConstraint(Type t, IExpr e) {
//        String n = "|#is_" + t.toString() + "#|";
//        return F.fcn(F.symbol(n),e);
        long min, max;
        switch (t.getTag()) {
            case BYTE:
                min = Byte.MIN_VALUE;
                max = Byte.MAX_VALUE;
                break;
            case SHORT:
                min = Short.MIN_VALUE;
                max = Short.MAX_VALUE;
                break;
            case CHAR:
                min = Character.MIN_VALUE;
                max = Character.MAX_VALUE;
                break;
            case INT:
                min = Integer.MIN_VALUE;
                max = Integer.MAX_VALUE;
                break;
            case LONG:
                min = Long.MIN_VALUE;
                max = Long.MAX_VALUE;
                break;
            default:
                return null;
        }
        return F.fcn(andSym, 
                F.fcn(leSym, numeral(min), e), 
                F.fcn(leSym, e, F.numeral(max)));
    }


    @Override
    public void visitIndexed(JCArrayAccess tree) {
        if (tree instanceof JmlBBArrayAccess) {
            JmlBBArrayAccess aa = (JmlBBArrayAccess)tree;
            // select(select(arraysId,a).i)
            String typeString = typeString(aa.indexed.type);
            //System.out.println("AACCESS " + tree + " " + tree.indexed.type + " " + tree.indexed.type.getClass() + " " + typeString );
            
            if (useStrings && aa.indexed.type.tsym == STRING) {
                result = F.fcn(F.symbol(stringAt), convertExpr(aa.indexed), convertIndex(aa.index));
            } else if (typeString.startsWith("org_jmlspecs_lang_")) { // FIXME - find a way to do better than string checking
            	result = F.fcn(selectSym,
            			convertExpr(aa.indexed),
            			convertIndex(aa.index)
            			);
            } else {
            	IExpr.IFcnExpr sel = F.fcn(selectSym,
            			convertExpr(aa.arraysId),
            			convertExpr(aa.indexed)
            			);
            	sel = F.fcn(selectSym,
            			sel,
            			convertIndex(aa.index)
            			);
            	result = sel;
            }
            return;
        }

        shouldNotBeCalled(tree);
    }

    /** Translates an array index. A \bigint index converted to int (e.g. a[i] with a \bigint i) is used
     * without the conversion: the index is checked to be within the array's bounds, hence in the int
     * range, before the access, so narrowing it would change nothing, but would make quantified
     * formulas over such indices much harder for the prover (#1018) */
    protected IExpr convertIndex(JCExpression index) {
        if (index instanceof JCTypeCast cast && cast.expr.type != null && cast.expr.type.tsym == BIGINT
                && treeutils.isIntegral(cast.type.getTag())) {
            return convertExpr(cast.expr);
        }
        // Under --esc-bv=mixed an index is always an Int
        return mixed ? convertExprAs(index, false) : convertExpr(index);
    }

    @Override
    public void visitConditional(JCConditional that) {
        result = F.fcn(iteSym, 
                convertExpr(that.cond), 
                convertExpr(that.truepart), 
                convertExpr(that.falsepart)
                );
    }


    /** A set of names of fields that are already defined */
    protected java.util.Set<String> defined = new java.util.HashSet<>();
    
    protected java.util.HashMap<String,Integer> seqLengths = new HashMap<>(); // FIXME - could change String to a sort expression when we have equals and a=hashCode for sort expressions
    protected java.util.HashMap<String,Integer> arrLengths = new HashMap<>();
    
    @Override
    public void visitSelect(JCFieldAccess tree) {
        // o.f becomes f[o] where f has sort (Array REF type)
        if (tree.selected != null) {
            JCExpression object = tree.selected;
            Symbol field = tree.sym;
            if (object.type.tsym == RANGE) {
            	IExpr sel = convertExpr(object);
            	if (field.name.toString().equals("lo")) {
            		result = F.fcn(F.symbol(rangelo),sel);
            	} else if (field.name.toString().equals("hi")) {
            		result = F.fcn(F.symbol(rangehi),sel);
            	} else {
                    result = F.fcn(F.symbol(rangeex),sel);
            	}
            } else if (object.type.tsym == TYPE && field.name.toString().equals("numargs")) {
                result = F.fcn(F.symbol(numargs), convertExpr(object));
            	// FIXME - why do arrays use this branch instead of the one at the bottom
            //} else if (field.name != names.length || !(tree.selected.type instanceof Type.ArrayType || tree.selected.type.toString().startsWith("org.jmlspecs.lang"))) {
            } else if (field.name != names.length || !(tree.selected.type.tsym.toString().startsWith("org.jmlspecs.lang"))) {
                // Non-length selection
                String encName;
                if (Utils.instance(context).isJMLStatic(field) || true) {
                    String ostr = className(tree.sym.owner);
                    String nstr = tree.name.toString();
                    // FIXME: SHould not have to do this check -- means that naming is inconsistent in JmlAssertionAdder or BasicBlocker2
                    if (!nstr.startsWith(ostr)) nstr = ostr + "_" + nstr;
                    encName = makeBarEnclosedString(nstr);
                } else {
                    encName = makeBarEnclosedString(className(tree.sym.owner) + "_" + tree.name.toString());
                }
                IExpr.ISymbol name = F.symbol(encName);
                if (useStrings && field.name.toString().equals("empty") && isStringClass(field.owner)) {
                    result = stringLiteral("");
                    return;
                }
                if (defined.add(encName)) {
                    ISort arrsort = F.createSortExpression(arraySym,convertSort(object.type),convertSort(field.type));
                    ICommand c = new C_declare_fun(name,emptyList,arrsort);
                    commands.add(c);
                }
                if (Utils.instance(context).isJMLStatic(field)) {
                    result = name;
                } else {
                    result = F.fcn(selectSym,
                                name,
                                object == null ? thisSym: convertExpr(object)
                                );
                }
           } else if (object.type.tsym.toString().equals("org.jmlspecs.lang.internal.string")) {
            	// String length
            	IExpr sel = convertExpr(object);
            	result = F.fcn(stringLengthSym,sel);
            	return;
            } else if (object.type.tsym.toString().startsWith("org.jmlspecs.lang.internal.seq")) {
        		Type t = object.type.getTypeArguments().head;
        		var sort = convertSort(t).toString();
        		Integer v = seqLengths.get(sort);
            	if (v == null) {
            		v = seqLengths.size();
            		seqLengths.put(sort, v);
            		if (useBV) addCommand(smt,"(declare-fun " + "seqLength"+v + "((Array |#BV32#| " + sort + ")) |#BV32#|)");
            		else       addCommand(smt,"(declare-fun " + "seqLength"+v + "((Array Int " + sort + ")) Int)");
            		// seq.jml: invariant length >= 0 (#1281)
            		if (useBV) addCommand(smt,"(assert (forall ((s (Array |#BV32#| " + sort + "))) (bvsge (seqLength"+v+" s) #x00000000)))");
            		else       addCommand(smt,"(assert (forall ((s (Array Int " + sort + "))) (>= (seqLength"+v+" s) 0)))");
            	}
            	// Sequence length
            	IExpr sel = convertExpr(object);
            	result = F.fcn(F.symbol("seqLength"+v),sel);
            	return;
            } else if (object.type.tsym.toString().startsWith("org.jmlspecs.lang.internal.array")) {
        		Type t = object.type.getTypeArguments().head;
                var sort = convertSort(t).toString();
        		Integer v = arrLengths.get(sort);
            	if (v == null) {
            		v = arrLengths.size();
            		arrLengths.put(sort, v);
            		if (useBV) addCommand(smt,"(declare-fun " + "arrLength"+v + "((Array |#BV32#| " + sort + ")) |#BV32#|)");
            		else       addCommand(smt,"(declare-fun " + "arrLength"+v + "((Array Int " + sort + ")) Int)");
            	}
            	// Sequence length
            	IExpr sel = convertExpr(object);
            	result = F.fcn(F.symbol("arrLength"+v),sel);
            	return;
            } else {
            	// Array length
                IExpr sel = convertExpr(object);
                result = F.fcn(selectSym,lengthSym,sel);
                return;
            }
        }
        else shouldNotBeCalled(tree);
    }
    
    @Override
    public void visitIdent(JCIdent tree) {
        String n = tree.name.toString();
        if (useStrings && (n.equals("org.jmlspecs.lang.internal.string_empty") || (n.equals("empty") && tree.sym != null && isStringClass(tree.sym.owner)))) {
            result = stringLiteral("");
            return;
        }
//        if (n.equals("length")) { // FIXME - not sure about this - length as array length is always a field name
//            System.out.println("IDENT " + tree + " " + tree.type);
//            result = F.symbol(arrayLength);
//        } else {
            result = F.symbol(makePQBarEnclosedString(tree));
//        }
    }
    
    // Linked: the distinct assertion lists the literals in the order they are numbered
    protected Map<Double,String> reals = new java.util.LinkedHashMap<Double,String>();
    
    protected Map<String,String> strings = new HashMap<>();
    
    @Override
    public void visitLiteral(JCLiteral tree) {
        Object v = tree.getValue();
        if (tree.typetag == TypeTag.BOOLEAN) {
           result = F.symbol((Boolean)v ?"true":"false"); 
        } else if (tree.typetag == TypeTag.INT || tree.typetag == TypeTag.LONG || tree.typetag == TypeTag.SHORT || tree.typetag == TypeTag.BYTE) {
        	long k = Long.parseLong(v.toString());
            if (useBV) {
            	int bits = tree.typetag == TypeTag.INT ? 32 :
                           tree.typetag == TypeTag.SHORT? 16 :
                           tree.typetag == TypeTag.CHAR? 16 :
        	               tree.typetag == TypeTag.BYTE? 8 :
            	           tree.typetag == TypeTag.LONG? 64 :
            	        	0;
            	int digits = bits/4;
            	String format = "%0" + digits + "x";
            	String s = String.format(format, k); // Since k is a long, negative numbers are padded out with f's to a long length
            	if (s.length() != digits) {
            	    s = s.substring(s.length()-digits);
            	}
            	result = F.hex(s); // The string should not have leading 0x
            } else {
                result = numeral(k);
            }
        } else if (tree.typetag == TypeTag.CHAR) {
            if (useBV) {
                int k = (Character)v;
                int bits = 16 ; // A CHAR is 16 bits
                int digits = bits/4;
                String format = "%0" + digits + "x";
                String s = String.format(format, k); // Since k is a int, negative numbers are padded out with f's to a int length
                if (s.length() != digits) {
                    s = s.substring(s.length()-digits);
                }
                result = F.hex(s); // The string should not have leading 0x
            } else {
                long k = (v instanceof Character) ? (long) ((Character)v).charValue() : Long.parseLong(v.toString());
                result = numeral(k);
            }
        } else if (tree.typetag == TypeTag.BOT) {
            result = nullSym;
        } else if (tree.typetag == TypeTag.CLASS && useStrings && tree.type != null && tree.type.tsym == STRING) {
            result = stringLiteral((String)tree.value);
        } else if (tree.typetag == TypeTag.CLASS) {
            // FIXME - every literal is different and we don't remember the value
            // FIXME _ literals are now different, but should they alwasy be?
            String lit = (String)tree.value;
            String sv = strings.get(lit);
            if (sv == null) {
                String ns = "STRINGLIT"+(++stringCount);
                ISymbol sym = F.symbol(ns); 
                ICommand c = new C_declare_fun(sym,emptyList, refSort);
                commands.add(c);
                result = sym;
                strings.put(lit, ns);
            } else {
                ISymbol sym = F.symbol(sv); 
                result = sym;
            }
        } else if (tree.typetag == TypeTag.FLOAT || tree.typetag == TypeTag.DOUBLE) {
            result = useFP ? makeFPValue((Number)v, tree.typetag) : fpr.literal(((Number)v).doubleValue());
        } else {
            notImpl(tree);
            super.visitLiteral(tree);
        }
    }
    
    ISymbol makeRealValue(Double v) {
        String id = reals.get(v);
        if (id == null) {
            if (Double.isNaN(v)) {
                id = "REALLIT_NAN";
            } else if (Double.isInfinite(v)) {
                if (v > 0) id = "REALLIT_PINF";
                else id = "REALLIT_NINF";
            } else {
                id = "REALLIT"+(++doubleCount);
            }
            reals.put(v, id);
            ISymbol sym = F.symbol(id);
            addReal(); // Makes sure there is a real sort declared
            ICommand c = new C_declare_fun(sym,emptyList,realSort); // use definefun and a constant FIXME
            if (Double.isFinite(v)) {
                // If the user typed a literal, the valye of s may be different than
                // what the user typed, because of FP precision
                String s = new java.math.BigDecimal(v).toPlainString();
                if (v < 0) s = s.substring(1);
                if (!s.contains(".")) s += ".0";
                if (v >= 0) {
                    c = new C_define_fun(sym,emptyDeclList,realSort,F.decimal(s));
                } else {
                    c = new C_define_fun(sym,emptyDeclList,realSort,F.fcn(negSym, F.decimal(s)));
                }
            }
            commands.add(c);
            return sym;
            // TODO: Would be best to create constants from the original text
        } else {
            ISymbol sym = F.symbol(id);
            return sym;
        }
    }
    
    /** A name made from source text, which has no parentheses or quotes: unbalanced ones (the text may be shortened)
     *  make jSMTLIB wait forever for the end of a solver's answer that contains the name (#1511) */
    protected String makeBarEnclosedString(JCTree tree) {
        String s = tree.toString();
        String plain = s.replaceAll("[()\"]", "_");
        return makeBarEnclosedString(plain.equals(s) ? s : plain + "~" + digest(s));
    }
    protected static String makeBarEnclosedString(String s) {
        if (s.startsWith("arrays") && s.indexOf('~') < 0) return s; // with a ~ it is a program's variable
        if (s.charAt(0) == '|') return s;
        s = s.replace('|','#').replace('\n', ' ').replace("\r","").replace("\\","#");
        if (s.length() > 40) {
            s = s.substring(0, 40) + "~" + digest(s); // not hashCode: different names can have the same one (#1207)
        }
        s = "|" + s + "|";
        return s;
    }
    
    /** A string of hexadecimal digits that differs, in practice, for different strings */
    private static String digest(String s) {
        try {
            byte[] d = java.security.MessageDigest.getInstance("SHA-256").digest(s.getBytes(java.nio.charset.StandardCharsets.UTF_8));
            return java.util.HexFormat.of().formatHex(d, 0, 8);
        } catch (java.security.NoSuchAlgorithmException e) {
            throw new AssertionError(e); // Every Java platform is required to have SHA-256
        }
    }

    protected String makePQBarEnclosedString(JCIdent id) {
        String nm;
        if (id.sym == null || id.sym.owner == null || !(id.sym.owner instanceof Symbol.ClassSymbol)) {
            // This is the case for generated names or local names
            nm = makeBarEnclosedString(id.name.toString());
        } else if (Utils.instance(context).isJMLStatic(id.sym)) {
            String ostr = className(id.sym.owner);
            String nstr = id.name.toString();
            // FIXME: SHould not have to do this check -- means that naming is inconsistent in JmlAssertionAdder or BasicBlocker2
            if (!nstr.startsWith(ostr)) nstr = ostr + "_" + nstr;
            nm = makeBarEnclosedString(nstr);
        } else {
            nm = makeBarEnclosedString(className(id.sym.owner) + "_" + id.name.toString());
        }
        return nm;
    }
    
    @Override
    public void visitReference(JCTree.JCMemberReference that) {
        String s = makeBarEnclosedString(that);
        ISymbol sym = F.symbol(s);
        functionSymbols.putIfAbsent(sym.value(), sym);
        addConstant(sym, refSort, that);
        result = sym;
    }
    
    // Insertion order, so that the distinct assertion is the same in every run (#1238). Keyed by name: a
    // reference translated twice gives two ISymbols, which jSMTLIB compares by identity, and a name listed
    // twice in the distinct assertion makes the assumptions inconsistent.
    Map<String,ISymbol> functionSymbols = new LinkedHashMap<>();
    
    @Override 
    public void visitLambda(JCTree.JCLambda that) {
        String s = makeBarEnclosedString(that);
        ISymbol sym = F.symbol(s);
        functionSymbols.putIfAbsent(sym.value(), sym);
        addConstant(sym, refSort, that);
//        if (addConstant(sym, refSort, that)) {
//            IExpr e = F.fcn(distinctSym, sym, nullSym);
//            ICommand c = new C_assert(e);
//            commands.add(c);
//        }
        result = sym;
   }



    @Override public void visitJmlPrimitiveTypeTree(JmlPrimitiveTypeTree that) { notImpl(that); } // FIXME - maybe
    @Override public void visitJmlSetComprehension(JmlSetComprehension that)   { notImpl(that); }
    @Override public void visitJmlSingleton(JmlSingleton that)                 { notImpl(that); }
    @Override public void visitJmlRange(JmlRange that) { 
    	result = F.fcn(F.symbol(rangefcn), convertExpr(that.lo), convertExpr(that.hi));
    }

    @Override public void visitLetExpr(LetExpr that) { 
        
        Iterator<JCStatement> iter = that.defs.iterator();
        result = doLet(iter,that.expr);
    }
    
    // We need to create nested let expressions because the SMT let expression
    // does parallel bindings of initializers to variables, while Java does
    // sequential bindings. So we also need unique bound identifiers.
    private IExpr doLet(Iterator<JCStatement> iter, JCExpression expr) {
    	// FIXME
        if (iter.hasNext()) {
            JCVariableDecl decl = (JCVariableDecl)iter.next();
            IExpr.ISymbol sym = F.symbol(makeBarEnclosedString(decl.name.toString()));
            boundNames.add(sym.toString());
            IExpr e = convertExpr(decl.init);
            List<IBinding> bindings = new LinkedList<IBinding>();
            bindings.add(F.binding(sym,e));
            bindingScope.add(F.declaration(sym, convertSort(decl.type)));
            try {
                return F.let(bindings, doLet(iter,expr));
            } finally {
                bindingScope.removeLast();
            }
        } else {
            return convertExpr(expr);
        }
    }

    @Override
    public void visitJmlQuantifiedExpr(JmlQuantifiedExpr that) {
        boolean prev = inQuant;
        boolean prevUntriggered = inUntriggeredQuant;
        try {
            IExpr typeConstraint = null;
            inQuant = true;
            if (axiomCallee(that) == null) for (JCVariableDecl decl: that.decls) quantifiedVars.add(decl.sym);
            inUntriggeredQuant = that.triggers == null || that.triggers.isEmpty();
            List<IDeclaration> params = new LinkedList<IDeclaration>();
            for (JCVariableDecl decl: that.decls) {
                IExpr.ISymbol sym = F.symbol(makeBarEnclosedString(decl.name.toString()));
                boundNames.add(sym.toString());
                boolean outer = useBV;
                if (mixed) useBV = classifier.isBV(decl);
                ISort sort = convertSort(decl.type);
                useBV = outer;
                params.add(F.declaration(sym, sort));
                if (decl.type.isPrimitive() && sort == intSort && !decl.type.toString().contains("\\")) {
                    IExpr c = makeTypeConstraint(decl.type, sym);
                    typeConstraint = typeConstraint == null ? c : F.fcn(andSym, typeConstraint, c);
                }
            }
            List<IDeclaration> outerScope = new LinkedList<>(bindingScope);
            bindingScope.addAll(params);
            IExpr range, value;
            try {
                range = convertExpr(that.range);
                value = convertExpr(that.value);
            } finally {
                for (int i = 0; i < params.size(); i++) bindingScope.removeLast();
            }
            switch (that.kind.keyword()) {
            case QuantifiedExpressions.qforallID:
                if (range != null) value = F.fcn(impliesSym,range,value);
                if (typeConstraint != null && (that.range == null || treeutils.isTrueLit(that.range))) value = F.fcn(impliesSym, typeConstraint, value);
                if (that.triggers != null && !that.triggers.isEmpty()) {
                    List<IExpr> triggers = convertTriggers(that.triggers);
                    result = F.forall(params,value,triggers);
                } else {
                    result = F.forall(params,value);
                }
                break;
            case QuantifiedExpressions.qexistsID:
                if (range != null) value = F.fcn(andSym,range,value);
                if (typeConstraint != null && (that.range == null || treeutils.isTrueLit(that.range))) value = F.fcn(andSym, typeConstraint, value);
                if (that.triggers != null && !that.triggers.isEmpty()) {
                    List<IExpr> triggers = convertTriggers(that.triggers);
                    result = F.exists(params,value,triggers);
                } else {
                    result = F.exists(params,value);
                }
                break;
            case QuantifiedExpressions.qsumID:
            case QuantifiedExpressions.qproductID:
            case QuantifiedExpressions.qnumofID:
                result = recursiveQuantifier(that, range, value, params, outerScope);
                if (result == null) result = unsupportedQuantifier(that); // not a form that can be translated
                break;
            default:
                result = unsupportedQuantifier(that);
            }
            // Can't do this, because then the quantified expression is evaluated
            // in the wrong context (I think)
            if (false && !prev) {
                // Because SMTLIB does not allow getValue to have arguments containing
                // quantifiers, we do the following: as long as the quantified
                // expression is not nested within another (technically could be
                // as long as it is closed), we define a temporary variable to
                // hold its value. We could use named 
                // SMTLIB expressions, but I'm not sure how widespread support
                // for that feature is.
                ISymbol tmp = F.symbol("_JMLSMT_tmp_" + (++uniqueCount));
                ICommand c = new C_declare_fun(tmp,emptyList,boolSort);
                commands.add(c);
                c = new C_assert(F.fcn(eqSym,  tmp, result));
                commands.add(c);
                result = tmp;
            }
        } finally {
            inQuant = prev;
            inUntriggeredQuant = prevUntriggered;
            for (JCVariableDecl decl: that.decls) quantifiedVars.remove(decl.sym);
        }
    }

    /** Translates the triggers of a quantified expression, each in its own representation: a coerced term
     * would match no term of the formula (#1391) */
    protected List<IExpr> convertTriggers(List<JCExpression> triggers) {
        inTriggers = true;
        try {
            if (!mixed) return convertExprList(triggers);
            List<IExpr> newargs = new LinkedList<IExpr>();
            for (JCExpression e: triggers) newargs.add(convertExprAs(e, classifier.isBV(e)));
            return newargs;
        } finally {
            inTriggers = false;
        }
    }

    // FIXME - review and implement all these generic type visit functions,
    // or declare that they should not be called
    
    @Override
    public void visitTypeIdent(JCPrimitiveTypeTree tree) {
        notImpl(tree);
        super.visitTypeIdent(tree);
    }

    @Override
    public void visitTypeArray(JCArrayTypeTree tree) {
        notImpl(tree);
        super.visitTypeArray(tree);
    }

    @Override
    public void visitTypeApply(JCTypeApply tree) {
        notImpl(tree);
        super.visitTypeApply(tree);
    }

    @Override
    public void visitTypeUnion(JCTypeUnion tree) {
        notImpl(tree);
        super.visitTypeUnion(tree);
    }

    @Override
    public void visitTypeParameter(JCTypeParameter tree) {
        notImpl(tree);
        super.visitTypeParameter(tree);
    }

    @Override
    public void visitWildcard(JCWildcard tree) {
        notImpl(tree);
        super.visitWildcard(tree);
    }

    @Override
    public void visitTypeBoundKind(TypeBoundKind tree) {
        notImpl(tree);
        super.visitTypeBoundKind(tree);
    }
    
    // These should all be translated away prior to calling the basic blocker,
    // or should never be called in the first place, because they are not
    // expressions
    // FIXME - what about calls of anonymous classes
    @Override public void visitTopLevel(JCCompilationUnit that)    { shouldNotBeCalled(that); }
    @Override public void visitImport(JCImport that)               { shouldNotBeCalled(that); }
    @Override public void visitMethodDef(JCMethodDecl that)        { shouldNotBeCalled(that); }
 //   @Override public void visitJmlMethodDecl(JmlMethodDecl that)  { shouldNotBeCalled(that); }
    @Override public void visitJmlBinary(JmlBinary that)           { shouldNotBeCalled(that); }
    @Override public void visitJmlChoose(JmlChoose that)           { shouldNotBeCalled(that); }
//    @Override public void visitJmlClassDecl(JmlClassDecl that)           { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodSig(JmlMethodSig that) { shouldNotBeCalled(that); }
    @Override public void visitJmlDoWhileLoop(JmlDoWhileLoop that)  { shouldNotBeCalled(that); }
    @Override public void visitJmlEnhancedForLoop(JmlEnhancedForLoop that) { shouldNotBeCalled(that); }
    @Override public void visitJmlForLoop(JmlForLoop that) { shouldNotBeCalled(that); }
    @Override public void visitJmlGroupName(JmlGroupName that) { shouldNotBeCalled(that); }
    @Override public void visitJmlLblExpression(JmlLblExpression that) { shouldNotBeCalled(that); }    
    @Override public void visitJmlMethodClauseCallable(JmlMethodClauseCallable that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseConditional(JmlMethodClauseConditional that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseDecl(JmlMethodClauseDecl that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseExpr(JmlMethodClauseExpr that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseGroup(JmlMethodClauseGroup that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseSignals(JmlMethodClauseSignals that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseSigOnly(JmlMethodClauseSignalsOnly that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodClauseStoreRef(JmlMethodClauseStoreRef that) { shouldNotBeCalled(that); }
    @Override public void visitJmlMethodSpecs(JmlMethodSpecs that)           { shouldNotBeCalled(that); }
    @Override public void visitJmlModelProgramStatement(JmlModelProgramStatement that) { shouldNotBeCalled(that); }
    @Override public void visitJmlSpecificationCase(JmlSpecificationCase that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStatementDecls(JmlStatementDecls that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStatementExpr(JmlStatementExpr that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStatementLoopExpr(JmlStatementLoopExpr that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStatementLoopModifies(JmlStatementLoopModifies that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStatementSpec(JmlStatementSpec that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStoreRefArrayRange(JmlStoreRefArrayRange that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStoreRefKeyword(JmlStoreRefKeyword that) { shouldNotBeCalled(that); }
    @Override public void visitJmlStoreRefListExpression(JmlStoreRefListExpression that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseConditional(JmlTypeClauseConditional that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseConstraint(JmlTypeClauseConstraint that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseExpr(JmlTypeClauseExpr that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseIn(JmlTypeClauseIn that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseInitializer(JmlTypeClauseInitializer that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseMaps(JmlTypeClauseMaps that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseMonitorsFor(JmlTypeClauseMonitorsFor that) { shouldNotBeCalled(that); }
    @Override public void visitJmlTypeClauseRepresents(JmlTypeClauseRepresents that) { shouldNotBeCalled(that); }
    @Override public void visitJmlWhileLoop(JmlWhileLoop that) { shouldNotBeCalled(that); }

    @Override public void visitClassDef(JCClassDecl that) { shouldNotBeCalled(that); }
    @Override public void visitVarDef(JCVariableDecl that)  { shouldNotBeCalled(that); }
    @Override public void visitSkip(JCSkip that) { shouldNotBeCalled(that); }
    @Override public void visitBlock(JCBlock that) { shouldNotBeCalled(that); }
    @Override public void visitDoLoop(JCDoWhileLoop that) { shouldNotBeCalled(that); }
    @Override public void visitWhileLoop(JCWhileLoop that) { shouldNotBeCalled(that); }
    @Override public void visitForLoop(JCForLoop that) { shouldNotBeCalled(that); }
    @Override public void visitForeachLoop(JCEnhancedForLoop that) { shouldNotBeCalled(that); }
    @Override public void visitLabelled(JCLabeledStatement that) { shouldNotBeCalled(that); }
    @Override public void visitSwitch(JCSwitch that) { shouldNotBeCalled(that); }
    @Override public void visitCase(JCCase that) { shouldNotBeCalled(that); }
    @Override public void visitSynchronized(JCSynchronized that) { shouldNotBeCalled(that); }
    @Override public void visitTry(JCTry that) { shouldNotBeCalled(that); }
    @Override public void visitCatch(JCCatch that) { shouldNotBeCalled(that); }
    @Override public void visitIf(JCIf that) { shouldNotBeCalled(that); }
    @Override public void visitExec(JCExpressionStatement that) { shouldNotBeCalled(that); }
    @Override public void visitBreak(JCBreak that) { shouldNotBeCalled(that); }
    @Override public void visitContinue(JCContinue that) { shouldNotBeCalled(that); }
    @Override public void visitReturn(JCReturn that) { shouldNotBeCalled(that); }
    @Override public void visitThrow(JCThrow that) { shouldNotBeCalled(that); }
    @Override public void visitAssert(JCAssert that) { shouldNotBeCalled(that); }
    @Override public void visitAnnotation(JCAnnotation that) { shouldNotBeCalled(that); }
    @Override public void visitModifiers(JCModifiers that) { shouldNotBeCalled(that); }
    @Override public void visitErroneous(JCErroneous that) { shouldNotBeCalled(that); }

}
