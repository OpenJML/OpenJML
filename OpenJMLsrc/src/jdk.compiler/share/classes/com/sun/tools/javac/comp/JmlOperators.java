package com.sun.tools.javac.comp;

import org.jmlspecs.openjml.ext.JmlPrimitiveTypes;

import com.sun.tools.javac.code.*;
import com.sun.tools.javac.code.Symbol.OperatorSymbol;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.resources.CompilerProperties.Errors;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.Log;
import com.sun.tools.javac.util.List;
import com.sun.tools.javac.util.Name;
import com.sun.tools.javac.util.JCDiagnostic.DiagnosticPosition;

public class JmlOperators extends Operators {

    Context context;
    public final Symtab syms; // Cached instance of Symtab for the given context

    protected JmlOperators(Context context) {
        super(context);
        this.context = context;
        syms = Symtab.instance(context);
    }

    public static void preRegister(Context context) {
        context.put(Operators.operatorsKey, new Context.Factory<Operators>() {
            @Override
            public JmlOperators make(Context context) { 
                return new JmlOperators(context);
            }
        });
    }

    public OperatorSymbol resolveBinary(DiagnosticPosition pos, JCTree.Tag tag, Type op1, Type op2) {
        JmlTypes jtype = JmlTypes.instance(context);
        if (op1.isErroneous()) return noOpSymbol;
        if (op2.isErroneous()) return noOpSymbol;
        // Numeric operators with \bigint or \real operands, or in JML with BigInteger or BigDecimal operands,
        // which unbox to \bigint and \real (#1298)
        boolean jml = JmlResolve.instance(context).allowJML();
        Type u1 = jml ? jtype.jmlUnboxedTypeOrType(op1) : op1;
        Type u2 = jml ? jtype.jmlUnboxedTypeOrType(op2) : op2;
        if (jtype.isJmlNumeric(u1) || jtype.isJmlNumeric(u2)) return resolveJmlNumeric(pos, tag, op1, op2, u1, u2);

        boolean b1 = jtype.isJmlTypeWithOps(op1); // OPENJML -- cf Issue 848
        boolean b2 = jtype.isJmlTypeWithOps(op2); // OPENJML -- cf Issue 848
        if (b1 || b2) {
            Name opName = operatorName(tag);
            OperatorSymbol op = findOperator(opName, op1, op2);
            if (op != null) return op;
            org.jmlspecs.openjml.Utils.instance(context).error(pos, "jml.message", "No operator for " + op1 + " " + opName + " " + op2);
            return noOpSymbol;
        }
        return super.resolveBinary(pos,  tag,  op1, op2);
    }

    /** The operator of a numeric operation in which one unboxed operand (u1, u2) is \bigint or \real, as javac
     * resolves numeric operators: binary numeric promotion, except that a shift has the type of its promoted lhs;
     * == compares two reference operands as references (#1298). */
    private OperatorSymbol resolveJmlNumeric(DiagnosticPosition pos, JCTree.Tag tag, Type op1, Type op2, Type u1, Type u2) {
        JmlTypes jtype = JmlTypes.instance(context);
        Type BIGINT = JmlPrimitiveTypes.bigintTypeKind.getType(context);
        Name opName = operatorName(tag);
        boolean n1 = jtype.isNumeric(u1), n2 = jtype.isNumeric(u2);
        boolean i1 = jtype.isJmlNumeric(u1) ? u1.tsym == BIGINT.tsym : u1.isPrimitive() && jtype.isJavaIntegral(u1);
        boolean i2 = jtype.isJmlNumeric(u2) ? u2.tsym == BIGINT.tsym : u2.isPrimitive() && jtype.isJavaIntegral(u2);
        OperatorSymbol op = null;
        switch (tag) {
            case SL: case SR: case USR:
                if (!i1 || !i2) break;
                // a shift by a Java distance or a \bigint distance; a Java value shifted by a \bigint distance has
                // the type of the lhs, as for a long distance
                if (u1.tsym == BIGINT.tsym) op = findOperator(opName, BIGINT, u2.tsym == BIGINT.tsym ? BIGINT : syms.longType);
                else return super.resolveBinary(pos, tag, op1, syms.longType);
                break;
            case EQ: case NE:
                boolean r1 = !op1.isPrimitive() && !jtype.isJmlType(op1), r2 = !op2.isPrimitive() && !jtype.isJmlType(op2);
                if (r1 && r2) return super.resolveBinary(pos, tag, op1, op2); // reference comparison, e.g. two BigIntegers
                if (n1 && n2) op = findOperator(opName, jtype.jmlBinaryPromotion(u1, u2), jtype.jmlBinaryPromotion(u1, u2));
                break;
            case PLUS: case MINUS: case MUL: case DIV: case MOD: case LT: case LE: case GT: case GE:
                if (n1 && n2) op = findOperator(opName, jtype.jmlBinaryPromotion(u1, u2), jtype.jmlBinaryPromotion(u1, u2));
                break;
            case BITAND: case BITOR: case BITXOR:
                if (i1 && i2) op = findOperator(opName, BIGINT, BIGINT);
                break;
            default:
                break;
        }
        if (op != null) return op;
        Log.instance(context).error(pos, Errors.OperatorCantBeApplied1(opName, op1, op2));
        return noOpSymbol;
    }

    /** The operator entered for JML types with the given name and the (erasures of the) given operand types, or null */
    private /*@ nullable */ OperatorSymbol findOperator(Name opName, Type op1, Type op2) {
        JmlTypes jtype = JmlTypes.instance(context);
        Type eop1 = jtype.erasure(op1);
        Type eop2 = jtype.erasure(op2);
        for (var s: syms.predefClass.members().getSymbolsByName(opName, s -> s instanceof OperatorSymbol)) {
            OperatorSymbol op = (OperatorSymbol)s;
            var args = op.type.getParameterTypes();
            if (args.tail != null && args.tail.head != null && jtype.isSameType(jtype.erasure(args.head),eop1)
                    && jtype.isSameType(jtype.erasure(args.tail.head), eop2)) {
                return op;
            }
        }
        return null;
    }
    
    public OperatorSymbol resolveUnary(DiagnosticPosition pos, JCTree.Tag tag, Type op) {
    	JmlTypes jtype = JmlTypes.instance(context);
    	if (op.isErroneous()) return noOpSymbol;
    	// \\bigint and \\real operands, or in JML BigInteger and BigDecimal operands, which unbox to them (#1298);
    	// ++ and -- also box the result back, which a BigDecimal cannot
    	Type u = JmlResolve.instance(context).allowJML() ? jtype.jmlUnboxedTypeOrType(op) : op;
    	if (jtype.isJmlNumeric(u)) {
    		Name opName = operatorName(tag);
    		if (!tag.isIncOrDecUnaryOp() || jtype.isCastable(u, op)) {
    			for (var s: syms.predefClass.members().getSymbolsByName(opName, s -> s instanceof OperatorSymbol)) {
    				OperatorSymbol ops = (OperatorSymbol)s;
    				if (types.isSameType(ops.type.getParameterTypes().head, u)) return ops;
    			}
    		}
    		Log.instance(context).error(pos, Errors.OperatorCantBeApplied(opName, op));
    		return noOpSymbol;
    	}
    	if (jtype.isJmlTypeWithOps(op)) { // cf Issue 848
    		Name opName = operatorName(tag);
    		for (var s: syms.predefClass.members().getSymbolsByName(opName, s -> s instanceof OperatorSymbol)) {
    			OperatorSymbol ops = (OperatorSymbol)s;
    			var args = ops.type.getParameterTypes();
    			if (types.isSameType(args.head,op)) return ops;
    		}
    		org.jmlspecs.openjml.Utils.instance(context).error(pos, "jml.message", "No operator for " + opName + " " + op);
			return noOpSymbol;
    	}
        return super.resolveUnary(pos,  tag,  op);
    }

}
