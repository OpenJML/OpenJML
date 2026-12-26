package org.jmlspecs.openjml.esc;

import java.util.function.Function;

import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCExpression;
import com.sun.tools.javac.tree.JCTree.JCIdent;
import com.sun.tools.javac.tree.JCTree.JCLiteral;
import com.sun.tools.javac.tree.JCTree.JCParens;
import com.sun.tools.javac.tree.JCTree.JCTypeCast;
import com.sun.tools.javac.tree.JCTree.JCUnary;

/** Which bitwise operations have an exact form in mathematical integers (#1391): '&', '|' and '^' with a constant
 *  operand, shifts by a constant, and '~'. ClassCollector and SMTTranslator both use it, so that a method is given
 *  bit-vector arithmetic only for an operation that has no such form. */
public class BitwiseInt {

    /** The value of an integer constant expression (a literal, possibly negated, complemented, cast or
     *  parenthesized, or a compile-time constant), or null. [resolver] maps an identifier to the expression it
     *  stands for (a callee's formal to its actual argument, an SSA incarnation to its one definition), or gives null. */
    public static /*@nullable*/ Long constantValue(JCExpression e, /*@nullable*/ Function<JCIdent, JCExpression> resolver) {
        if (e == null) return null;
        if (e.type != null) {
            Object cv = e.type.constValue();
            if (cv instanceof Integer || cv instanceof Long || cv instanceof Short || cv instanceof Byte) return ((Number)cv).longValue();
            if (cv instanceof Character c) return (long)c.charValue();
        }
        Symbol sym = e instanceof JCIdent id ? id.sym : e instanceof JCTree.JCFieldAccess fa ? fa.sym : null;
        if (sym instanceof Symbol.VarSymbol vs) {
            Object cv = vs.getConstValue();
            if (cv instanceof Integer || cv instanceof Long || cv instanceof Short || cv instanceof Byte) return ((Number)cv).longValue();
            if (cv instanceof Character c) return (long)c.charValue();
        }
        if (e instanceof JCLiteral lit) {
            Object v = lit.getValue();
            if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte) return ((Number)v).longValue();
            if (v instanceof Character c) return (long)c.charValue();
            return null;
        }
        if (e instanceof JCParens p) return constantValue(p.expr, resolver);
        if (e instanceof JCUnary u) {
            Long v = constantValue(u.arg, resolver);
            if (v == null) return null;
            return switch (u.getTag()) {
                case NEG -> -v;
                case POS -> v;
                case COMPL -> ~v;
                default -> null;
            };
        }
        if (e instanceof JCTypeCast cast) {
            Long v = constantValue(cast.expr, resolver);
            if (v == null || cast.type == null) return null;
            return switch (cast.type.getTag()) {
                case LONG -> v;
                case INT -> (long)v.intValue();
                case SHORT -> (long)v.shortValue();
                case BYTE -> (long)v.byteValue();
                case CHAR -> (long)(char)v.longValue();
                default -> null;
            };
        }
        if (e instanceof JCIdent id && resolver != null) {
            JCExpression ex = resolver.apply(id);
            if (ex != null && ex != e) return constantValue(ex, resolver);
        }
        return null;
    }

    /** Whether the integer operation [op] on [lhs] and [rhs] has an exact form in mathematical integers */
    public static boolean hasExactIntForm(JCTree.Tag op, JCExpression lhs, JCExpression rhs, /*@nullable*/ Function<JCIdent, JCExpression> resolver) {
        return switch (op) {
            case BITAND, BITOR, BITXOR, BITAND_ASG, BITOR_ASG, BITXOR_ASG ->
                constantValue(rhs, resolver) != null || constantValue(lhs, resolver) != null;
            case SL, SR, USR, SL_ASG, SR_ASG, USR_ASG ->
                constantValue(rhs, resolver) != null;
            default -> true;
        };
    }

    /** Whether [tag] is an integral type tag that the forms above apply to */
    public static boolean isIntegral(TypeTag tag) {
        return tag == TypeTag.INT || tag == TypeTag.LONG || tag == TypeTag.SHORT || tag == TypeTag.BYTE || tag == TypeTag.CHAR;
    }
}
