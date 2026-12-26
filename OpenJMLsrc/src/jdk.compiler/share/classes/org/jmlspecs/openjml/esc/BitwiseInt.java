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
        if (e instanceof JCTree.JCBinary b && e.type != null && isIntegral(e.type.getTag())) {
            // javac folds constant expressions only in the source tree, not in the copies ESC makes of it
            Long l = constantValue(b.lhs, resolver);
            Long r = l == null ? null : constantValue(b.rhs, resolver);
            if (r == null) return null;
            boolean isLong = e.type.getTag() == TypeTag.LONG;
            long v;
            switch (b.getTag()) {
                case PLUS: v = l + r; break;
                case MINUS: v = l - r; break;
                case MUL: v = l * r; break;
                case BITAND: v = l & r; break;
                case BITOR: v = l | r; break;
                case BITXOR: v = l ^ r; break;
                case SL: v = isLong ? l << r : (long)(l.intValue() << r); break;
                case SR: v = isLong ? l >> r : (long)(l.intValue() >> r); break;
                case USR: v = isLong ? l >>> r : (long)(l.intValue() >>> r); break;
                default: return null;
            }
            return isLong ? v : (long)(int)v;
        }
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

    /** The most runs of one bits a constant operand of '&', '|' or '^' may have for the exact Int form to be used: each
     *  run adds two 'mod' terms, and solvers do better with bit-vectors on masks such as 0x5555... (#1391) */
    public static final int MAX_RUNS = 2;

    /** The constant operand of '&', '|' or '^' on [lhs] and [rhs] that has an exact Int form, or null */
    public static /*@nullable*/ Long exactConstant(JCExpression lhs, JCExpression rhs, /*@nullable*/ Function<JCIdent, JCExpression> resolver) {
        Long c = constantValue(rhs, resolver);
        if (c == null) c = constantValue(lhs, resolver);
        return c != null && runCount(c) <= MAX_RUNS ? c : null;
    }

    /** The number of maximal runs of one bits in the 64-bit pattern of c */
    public static int runCount(long c) {
        int n = 0;
        boolean in = false;
        for (int i = 0; i < 64; i++) {
            boolean bit = ((c >>> i) & 1) != 0;
            if (bit && !in) n++;
            in = bit;
        }
        return n;
    }

    /** Whether the integer operation [op] on [lhs] and [rhs] has an exact form in mathematical integers */
    public static boolean hasExactIntForm(JCTree.Tag op, JCExpression lhs, JCExpression rhs, /*@nullable*/ Function<JCIdent, JCExpression> resolver) {
        return switch (op) {
            case BITAND, BITOR, BITXOR, BITAND_ASG, BITOR_ASG, BITXOR_ASG ->
                exactConstant(lhs, rhs, resolver) != null;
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
