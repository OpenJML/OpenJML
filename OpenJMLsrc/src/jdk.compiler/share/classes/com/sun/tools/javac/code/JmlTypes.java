/*
 * This file is part of the OpenJML project. 
 * Author: David R. Cok
 * Reviewed: 2018-03-13
 */
package com.sun.tools.javac.code;

import java.util.HashMap;
import java.util.Iterator;
import java.util.Map;

import javax.tools.JavaFileObject;

import org.jmlspecs.openjml.JmlTree;
import org.jmlspecs.openjml.Strings;
import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjml.ext.JmlPrimitiveTypes;

import com.sun.tools.javac.jvm.ClassReader;
import com.sun.tools.javac.code.Symbol.ClassSymbol;
import com.sun.tools.javac.code.Symbol.MethodSymbol;
import com.sun.tools.javac.code.Symbol.OperatorSymbol;
import com.sun.tools.javac.code.Type.MethodType;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.comp.JmlEnter;
import com.sun.tools.javac.comp.JmlResolve;
import com.sun.tools.javac.jvm.ByteCodes;
import com.sun.tools.javac.main.JmlCompiler;
import com.sun.tools.javac.tree.JCTree.JCExpression;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.JCDiagnostic.DiagnosticPosition;
import com.sun.tools.javac.util.List;
import com.sun.tools.javac.util.Names;
import com.sun.tools.javac.util.Warner;


/** Extends Types to provide JML specific behavior, in particular support for
 * JML primitive types.
 */
public class JmlTypes extends Types {

    /** The owning compilation context - not to be changed after construction */
    final protected Context context;
    
    /** Returns the singleton instance of JmlTypes for this compilation context. */
    public static JmlTypes instance(Context context) {
        JmlTypes instance = (JmlTypes)context.get(typesKey);
        if (instance == null)
            instance = new JmlTypes(context);
        return instance;
    }
    
    /** Called to register the class to be used in the tool chain. */
    public static void preRegister(Context context) {
        context.put(Types.typesKey, new Context.Factory<Types>() {
            @Override
            public JmlTypes make(Context context) { 
                return new JmlTypes(context);
            }
        });
    }
    
    /** Constructs a new instance - should be used only by instance(), not called
     * directly; adds all function symbols for operations on JML primitive types.
     * @param context
     */
    protected JmlTypes(Context context) {
        super(context);
        this.context = context;
    }
    
    private boolean initialized = false;
    
    private void initialize() {
        if (!initialized) {
            TYPEsym = JmlPrimitiveTypes.TYPETypeKind.init(context);
            BIGINTsym = JmlPrimitiveTypes.bigintTypeKind.init(context);
            REALsym = JmlPrimitiveTypes.realTypeKind.init(context);
            STRINGsym = JmlPrimitiveTypes.stringTypeKind.init(context);
            SETsym = JmlPrimitiveTypes.setTypeKind.init(context);
            SEQsym = JmlPrimitiveTypes.seqTypeKind.init(context);
            MAPsym = JmlPrimitiveTypes.mapTypeKind.init(context);
            ARRAYsym = JmlPrimitiveTypes.arrayTypeKind.init(context);
            LOCSETsym = JmlPrimitiveTypes.locsetTypeKind.init(context);
            JmlPrimitiveTypes.intmapTypeKind.init(context);
            JmlPrimitiveTypes.intsetTypeKind.init(context);
            JmlPrimitiveTypes.rangeTypeKind.init(context);
            JmlPrimitiveTypes.datagroupTypeKind.init(context);
            initialized = true;
        }
    }
    
    private Symbol.TypeSymbol TYPEsym;
    private Symbol.TypeSymbol BIGINTsym;
    private Symbol.TypeSymbol REALsym;
    private Symbol.TypeSymbol STRINGsym;
    private Symbol.TypeSymbol SETsym;
    private Symbol.TypeSymbol SEQsym;
    private Symbol.TypeSymbol MAPsym;
    private Symbol.TypeSymbol ARRAYsym;
    private Symbol.TypeSymbol LOCSETsym;
        
    public Symbol.TypeSymbol TYPEsym() { initialize(); return TYPEsym; }
    public Symbol.TypeSymbol BIGINTsym() { initialize(); return BIGINTsym; }
    public Symbol.TypeSymbol REALsym() { initialize(); return REALsym; }
    public Symbol.TypeSymbol STRINGsym() { initialize(); return STRINGsym; }
    public Symbol.TypeSymbol RANGEsym() { initialize(); return JmlPrimitiveTypes.rangeTypeKind.getSymbol(context); }
    public Symbol.TypeSymbol SETsym() { initialize(); return SETsym; }
    public Symbol.TypeSymbol SEQsym() { initialize(); return SEQsym; }
    public Symbol.TypeSymbol MAPsym() { initialize(); return MAPsym; }
    public Symbol.TypeSymbol ARRAYsym() { initialize(); return ARRAYsym; }
    public Symbol.TypeSymbol LOCSETsym() { initialize(); return LOCSETsym; }
    
    /** Overrides Types.isSameType with functionality for JML primitive types. */
    @Override
    public boolean isSameType(Type t, Type s) {
        if (isJmlType(t) || isJmlType(s)) {
            if (t.tsym != s.tsym) return false;
            var titer = t.getTypeArguments().iterator();
            var siter = s.getTypeArguments().iterator();
            while (titer.hasNext() && siter.hasNext()) {
                if (!isSameType(titer.next(),siter.next())) return false;
            }
            return !titer.hasNext() && !siter.hasNext();

        }
        return super.isSameType(t, s);
    }

    /** Returns true if t1, after stripping type-use annotations, is the same type as t2.
     *  Useful when t1 may be an annotated variant (e.g. @NonNull String) and t2 is the
     *  bare type (e.g. syms.stringType), and the caller wants to match regardless of
     *  annotation metadata. */
    public boolean isSameTypeWithoutAnnotations(Type t1, Type t2) {
        return isSameType(t1.stripMetadata(), t2);
    }

    /** Overrides Types.disjointType with functionality for JML primitive types. */
    // FIXME - this is not a correct implementation given the comment on the overridden method
    @Override
    public boolean disjointType(Type t, Type s) {
        boolean bt = isJmlType(t);
        boolean bs = isJmlType(s);
        if (bt != bs) return true;
        if (!bt) return super.disjointType(t, s);
        return t != s;
    }
    
    /** Overrides Types.isAssignable with functionality for JML primitive types. */
    // As in javac, assignment conversion is loose invocation conversion (isConvertible) plus the narrowing of
    // constants, so the JML conversions are stated only in isConvertible and isSubtypeUnchecked (#1298)
    @Override
    public boolean isAssignable(Type t, Type s, Warner warn) {
        //if (isJmlType(s) || isJmlType(t)) System.out.println("ISASSIGNABLE " + t + " " + s);
        if (s == t) return true;
        // Only for JML types: during inference isSameType adds equality bounds to inference variables,
        // where javac's isAssignable adds only subtype bounds (#784)
        if ((isJmlType(s) || isJmlType(t)) && isSameType(s,t)) return true;
        // FIXME - should get rid of the following - not sure why it is here
        if ((s instanceof JmlListType) != (t instanceof JmlListType)) return false;
        if ((s instanceof JmlListType) && (t instanceof JmlListType)) {
            Iterator<Type> siter = ((JmlListType)s).types.iterator();
            Iterator<Type> titer = ((JmlListType)t).types.iterator();
            if (siter.hasNext() && titer.hasNext()) {
                if (!isAssignable(titer.next(), siter.next(), warn)) return false;
            }
            if (!siter.hasNext() && !titer.hasNext()) return false;
        }
        
        return super.isAssignable(t, s, warn);
    }
    
    /** True for \\bigint and \\real, the JML numeric types. */
    // Uses the fields: it is called from isSubtype, also before the JML types are initialized
    public boolean isJmlNumeric(Type t) {
        return BIGINTsym != null && (t.tsym == BIGINTsym || t.tsym == REALsym);
    }
    
    /** True if t is a Java floating-point type, primitive or boxed. */
    public boolean isAnyFloating(Type t) {
        var tag = unboxedTypeOrType(t).getTag();
        return tag == TypeTag.FLOAT || tag == TypeTag.DOUBLE;
    }
    
    /** The JML analog of unboxing: a wrapper type unboxes to its primitive type, java.math.BigInteger to \\bigint
     * and java.math.BigDecimal to \\real (#1298); any other type is returned unchanged. */
    public Type jmlUnboxedTypeOrType(Type t) {
        if (t.tsym == syms.bigIntegerType.tsym) return BIGINTsym().type;
        if (t.tsym == syms.bigDecimalType.tsym) return REALsym().type;
        return unboxedTypeOrType(t);
    }

    /** The JML analog of boxing: \\bigint boxes to java.math.BigInteger; \\real has no boxed type (#1298). */
    public /*@ nullable */ Type jmlBoxedType(Type t) {
        return t.tsym == BIGINTsym() ? syms.bigIntegerType : null;
    }
    
    /** True if the JML numeric type s is a widening of t, the analog of primitive subtyping in javac:
     * integral types widen to \\bigint, and numeric types and \\bigint widen to \\real (#1298). */
    private boolean jmlWidens(Type t, Type s) {
        if (BIGINTsym == null) return false;
        if (s.tsym == BIGINTsym) return t.tsym == BIGINTsym || (t.isPrimitive() && isJavaIntegral(t));
        if (s.tsym == REALsym) return isJmlNumeric(t) || (t.isPrimitive() && isNumeric(t));
        return false;
    }
    
    /** The type to which binary numeric promotion brings two operands, at least one of them \\bigint or \\real:
     * each is unboxed, then the result is \\real if either is \\real or floating-point, else \\bigint.
     * Returns null if either operand is not numeric (#1298). */
    public Type jmlBinaryPromotion(Type t, Type s) {
        Type tu = jmlUnboxedTypeOrType(t);
        Type su = jmlUnboxedTypeOrType(s);
        if (!isJmlNumeric(tu) && !isJmlNumeric(su)) return null;
        if (!(isJmlNumeric(tu) || (tu.isPrimitive() && isNumeric(tu)))) return null;
        if (!(isJmlNumeric(su) || (su.isPrimitive() && isNumeric(su)))) return null;
        if (tu.tsym == REALsym() || su.tsym == REALsym() || isAnyFloating(tu) || isAnyFloating(su)) return REALsym().type;
        return BIGINTsym().type;
    }
    
    /** True if t is a primitive Java numeric type, \\bigint or \\real; not boxed types (cf. isAnyNumeric). */
    public boolean isNumeric(Type t) {
        int i = t.getTag().ordinal();
        return i >= TypeTag.BYTE.ordinal() && i <= TypeTag.DOUBLE.ordinal()|| t.tsym == BIGINTsym || t.tsym == REALsym;
    }
    
    /** True if the type is a numeric type including boxed and JML types. */
    public boolean isAnyNumeric(Type t) {
        if (isAnyIntegral(t)) return true;
        if (t.tsym == REALsym) return true;
        if (t instanceof Type.TypeVar) return false;
        t = unboxedTypeOrType(t);
        return isNumeric(t);
    }
    
    /** True if the Java tag is a Java integral type. */
    public boolean isJavaIntegral(Type t) {
        return t.getTag().isSubRangeOf(TypeTag.LONG);
    }
    
    /** True if the type is an integral type including boxed and JML types. */
    public boolean isAnyIntegral(Type t) {
        if (t.tsym == BIGINTsym) return true;
        if (t instanceof Type.TypeVar) return false;
        if (t.tsym == syms.bigIntegerType.tsym) return true;
        t = unboxedTypeOrType(t);
        return isJavaIntegral(t);
    }
    
    /** Returns true if the type allows indexing by some type */
    public boolean isArray(Type t) {
        if (isJmlType(t)) {
            Type arrayLikeType = JmlAttr.instance(context).JMLArrayLike;
            return isSubtype(t, arrayLikeType);
        }
        return super.isArray(t);
    }
    
    /** Returns true if the type allows indexing by integer indices */
    public boolean isIntArray(Type t) {
        if (isJmlType(t)) {
            Type arrayLikeType = JmlAttr.instance(context).JMLIntArrayLike;
            return isSubtype(t, arrayLikeType);
        }
        return super.isArray(t);
    }
    
    /** Returns the element type of a Java array or JML collection type */
    public Type elemtype(Type t) {
        Type elemtype = super.elemtype(t);
        if (elemtype != null || !isArray(t)) return elemtype;
        List<Type> args = t.getTypeArguments();
        int n = args.length();
        if (n == 0) {
            if (t.tsym == STRINGsym) return syms.charType;
            return syms.booleanType; // intset
        } else if (n == 1) {
            if (t.tsym == SETsym) return syms.booleanType;
            return args.head;
        } else {
            return args.last();    // map
        }
    }
    
    /** Returns the index type of a Java array or JML collection type */
    public Type indexType(Type t) {
        if (t instanceof Type.ArrayType) return syms.intType;
        if (isIntArray(t)) return BIGINTsym.type;
        List<Type> args = t.getTypeArguments();
        return args.head;
    }
    
    /** Overrides Types.isConvertible with functionality for JML primitive types. */
    // As in javac, loose invocation conversion: strict conversion (isSubtypeUnchecked), or unboxing followed by
    // widening; JML values are never boxed. java.math.BigInteger unboxes to \\bigint (#1298).
    // Also:  String, char -> \\string
    @Override
    public boolean isConvertible(Type t, Type s, Warner warn) {
        if (isJmlType(s) || isJmlType(t)) {
            if (t.hasTag(TypeTag.ERROR)) return true;
            if (t.getTag() == TypeTag.BOT) return false;
            
            //System.out.println("ISCONVERTIBLE " + t + " " + s);
            if (isSubtypeUnchecked(t, s, warn)) return true;
            if (t.tsym == s.tsym) {
                if (t.getTypeArguments().nonEmpty()) return isSameType(t,s);
                return true;
            }
            if (isJmlNumeric(s)) {
                Type u = jmlUnboxedTypeOrType(t);
                return u != t && isSubtypeUnchecked(u, s, warn);
            }
            Type box = jmlBoxedType(t);
            if (box != null && !isJmlType(s)) return isSubtype(box, s); // boxing, then widening (#1298)
            if (s.tsym == STRINGsym) {
                if (t.tsym == syms.stringType.tsym) return true;
                if (t.tsym == syms.charType.tsym) return true;
                return false;
            }
            return false;
        }
        return super.isConvertible(t, s, warn);
    }
    
    /** Overrides Types.isSubtype with functionality for JML primitive types. */
    // As javac treats primitive widening as primitive subtyping, integral types are subtypes of \\bigint, and
    // numeric types and \\bigint of \\real; an array of JML numeric elements, like one of primitive elements,
    // is a subtype only of an array of the same element type (#1298)
    @Override
    public boolean isSubtype(Type t, Type s, boolean capture) {
        if (isJmlNumeric(s) && (t.isPrimitive() || isJmlNumeric(t))) return jmlWidens(t, s);
        if (t instanceof Type.ArrayType && s instanceof Type.ArrayType && isJmlNumeric(elemtype(t))) {
            return isSameType(elemtype(t), elemtype(s));
        }
        return super.isSubtype(t, s, capture);
    }
    
    /** Overrides Types.isSubtypeUnchecked with functionality for JML primitive types. */
    // This call affects whether actuals match formals in the strict phase of method resolution.
    // JML primitive types are subtypes only of themselves and of their widenings (cf. isSubtype), not even of Object.
    @Override
    public boolean isSubtypeUnchecked(Type t, Type s, Warner warn) {
        if (isJmlType(s) || isJmlType(t)) return isSameType(t, s) || jmlWidens(t, s);  // FIXME - should this use the Warner?
        if (t instanceof Type.ArrayType && s instanceof Type.ArrayType && isJmlNumeric(elemtype(t))) {
            return isSameType(elemtype(t), elemtype(s));
        }
        return super.isSubtypeUnchecked(t, s, warn);
    }
            
    /** Overrides Types.boxedClass with functionality for JML primitive types. */
    // JML types are subject to neither boxing or unboxing
    @Override
    public ClassSymbol boxedClass(Type t) {
        if (isJmlType(t)) return (ClassSymbol)t.tsym;
        return super.boxedClass(t);
    }

    /** Overrides Types.unboxedType with functionality for JML primitive types. */
    // JML types are subject to neither boxing or unboxing
    @Override
    public Type unboxedType(Type t) {
        if (isJmlType(t)) return t;
    	return super.unboxedType(t);
    }

//    /** Overrides Types.isSubtype with functionality for JML primitive types. */
//    @Override
//    public boolean isSubtype(Type t, Type s, boolean capture) {
//        if (t == s) return true;
//        return super.isSubtype(t, s, capture);
//    }
    
    /** Overrides Types.containsType with functionality for JML primitive types. */
    // This method compares the lower-upper bound ranges of two types -- that is, the
    // extends and super declarations of a type argument.
    @Override
    public boolean containsType(Type t, Type s) {
        if (t == s) return true;
        if (isJmlType(t) || isJmlType(s)) return false;
        return super.containsType(t, s);
    }
    
    /** Local method to create a binary operation on JML types, adding it to the collection of predefined operators */
    public OperatorSymbol enterBinop(String name,
            Type left, Type right, Type res) {
        OperatorSymbol opsym = new OperatorSymbol(
                Names.instance(context).fromString(name),
                new MethodType(List.of(left, right), res,
                        List.<Type>nil(), null),
                ByteCodes.nop,
                Symtab.instance(context).predefClass);

        Symtab.instance(context).predefClass.members().enter(opsym);
        return opsym;
    }
    
    /** Local method to create a unary operation on JML types, adding it to the collection of predefined operators */
    public OperatorSymbol enterUnop(String name,
            Type arg,
            Type res) {
        OperatorSymbol sym =
                new OperatorSymbol(names.fromString(name),
                        new MethodType(List.of(arg),
                                res,
                                List.<Type>nil(),
                                null),
                                ByteCodes.nop,
                                Symtab.instance(context).predefClass);
        Symtab.instance(context).predefClass.members().enter(sym);
        return sym;
    }

    
    /** Overrides Types.isCastable with functionality for JML primitive types;
     * true if Type t is castable to Type s. */
    // FIXME - not sure when this is called, e.g. compared to isConvertible
    @Override
    public boolean isCastable(Type t, Type s, Warner warn) {
        if (isJmlNumeric(s) || isJmlNumeric(t)) {
            if (isConvertible(t,s)) return true;
            // Explicit numeric conversions (#1298), as javac's casting context: beyond the conversions above, a
            // narrowing between numeric primitive types, \\bigint and \\real, and a narrowing reference conversion
            // then unboxing. As in javac, a boxed value is not unboxed and then narrowed (e.g. (\\bigint)aDouble, cf.
            // (long)aDouble), nor is a value narrowed and then boxed (e.g. (Integer)g, cf. (Integer)aLong).
            if (isJmlNumeric(s)) {
                if (isJmlNumeric(t) || (t.isPrimitive() && isNumeric(t))) return true;
                // a narrowing reference conversion to the type that unboxes to s, then unboxing, as (int)anObject
                Type box = s.tsym == BIGINTsym() ? syms.bigIntegerType : syms.bigDecimalType;
                return !t.isPrimitive() && t.getTag() != TypeTag.BOT && !isJmlType(t) && isCastable(t, box, warn);
            }
            return s.isPrimitive() && isNumeric(s);
        }
        if (isJmlType(s) || isJmlType(t)) {
            if (isConvertible(t,s)) return true;
            if (t.tsym == s.tsym) return false;
        }
        return super.isCastable(t, s, warn);
    }
    
    /** Returns the class symbol for the given fully qualified name, creating and interning it if it does not already exist */
    public ClassSymbol createClass(String fqName) {
        try {
            return ClassReader.instance(context).enterClass(Names.instance(context).fromString(fqName));
        } catch (Throwable t) {
            Utils.conditionalPrintStack(t);
            return null;
        }
    }
    
    /** Returns true for a user-defined JML primitive type, that is, one not built in (#848). */
    public boolean isUserJmlType(Type ty) {
        return isJmlType(ty) && !ty.tsym.packge().toString().equals("org.jmlspecs.lang.internal");
    }

    private final java.util.Set<Symbol.TypeSymbol> userJmlTypesWithOps = new java.util.HashSet<>();

    /** Returns whether ty is a JML primitive type; for a user-defined one (#848), first enters its == and != operators,
     *  as a built-in JML type has. */
    public boolean isJmlTypeWithOps(Type ty) {
        if (!isJmlType(ty)) return false;
        if (isUserJmlType(ty) && userJmlTypesWithOps.add(ty.tsym)) {
            Type t = erasure(ty);
            enterBinop("==", t, t, syms.booleanType);
            enterBinop("!=", t, t, syms.booleanType);
        }
        return true;
    }

    /** Returns true if the given type is any JML primitive type. */
    public boolean isJmlType(Type ty) {
        if (!(ty instanceof Type.ClassType ct)) return false;
        if (ty.isErroneous()) return false;
        // This method is called while specs are entered, possibly before a class's supertypes are; calling
        // interfaces() then would cache an empty list in the class's erased type, which later makes subtype tests
        // wrong (#1103). So interfaces() is called only for the built-in JML types in org.jmlspecs.lang.internal.
        var prim = Symtab.instance(context).jmlPrimitiveType;
        if (!ct.tsym.packge().toString().equals("org.jmlspecs.lang.internal")) {
            // A user-defined primitive type (#848): read the declared interfaces, which are null until entered.
            var declared = ((Type.ClassType)ct.tsym.type).interfaces_field;
            return declared != null && declared.stream().anyMatch(t -> t.tsym == prim.tsym);
        }
        // It is simpler and quicker to test the interfaces directly rather than using isSubType. This test presumes that
        // any JML types have IJmlPrimitiveType as a direct interface.
        for (var t: interfaces(ct)) {
            if (t.tsym == prim.tsym) return true;
        }
        // This hack was added because the check above used to not always work.
        // (FIXME) Now it is a defensive test that the fix for the above does indeed work.
        // Possibly happens when there are significant parsing errors
        Utils.instance(context).warning(-1, "jml.message", "Type " + ty + " has lost its interfaces");
        return true;
    }
    

    /** Returns true iff the type is a datagroup. A field that is a model field and thereby a data group does not qualify. */
    public boolean isOnlyDatagroup(Type t) {
        // Careful: t can be something like (@org.jmlspecs.annotation.NonNull :: org.jmlspecs.lang.JMLDataGroup)
        return t == JmlPrimitiveTypes.datagroupTypeKind.getType(context);
        //return Utils.instance(context).isOnlyDatagroup(t);
    }
    
    /** Return true if this method is JML or declared in a JML file */
    @Override
    public boolean checkJML(MethodSymbol msym) { 
        if (Utils.isJML(msym.flags())) return true;
    	var e = com.sun.tools.javac.comp.Enter.instance(context).getEnv((Symbol.TypeSymbol)msym.owner);
    	if (e == null || e.toplevel.sourcefile.getKind() != JavaFileObject.Kind.SOURCE) return true; 
    	return false;
    }

}
