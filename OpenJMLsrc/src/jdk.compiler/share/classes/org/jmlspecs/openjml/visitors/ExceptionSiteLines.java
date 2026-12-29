/*
 * This file is part of the OpenJML project.
 */
package org.jmlspecs.openjml.visitors;

import java.util.HashSet;
import java.util.Set;

import com.sun.tools.javac.code.Flags;
import com.sun.tools.javac.code.Kinds;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.code.Types;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.tree.TreeInfo;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.DiagnosticSource;
import com.sun.tools.javac.util.Name;

/** Collects the lines of an attributed class that have an operation or a call to which a line annotation (allow, forbid,
 *  ignore) could apply, whatever the exceptions named (#1440). A 'throw new ..' does not count: it always throws. The line
 *  is that of the tree's preferred position, as when the annotations are used (JmlAssertionAdder.lineHandlings).
 *  In case of doubt a tree is counted, so that no annotation is falsely said to have no effect. */
public class ExceptionSiteLines extends JmlTreeScanner {

    private final Types types;
    private final DiagnosticSource source;
    private final Set<Integer> lines = new HashSet<>();

    /** The object creations that are the operand of a throw statement */
    private final Set<JCTree> thrown = new HashSet<>();

    public ExceptionSiteLines(Context context, Types types, DiagnosticSource source) {
        super(context, AST_JAVA_MODE);
        this.types = types;
        this.source = source;
    }

    public boolean contains(long line) { return lines.contains((int)line); }

    private void add(JCTree t) {
        if (t != null) lines.add(source.getLineNumber(t.getPreferredPosition()));
    }

    @Override
    public void scan(JCTree t) {
        if (t == null) return;
        if (t instanceof JCThrow th) {
            // throw e; throws a NullPointerException if e is null
            var e = TreeInfo.skipParens(th.expr);
            if (e instanceof JCNewClass) {
                thrown.add(e);
            } else {
                add(th);
                add(th.expr);
            }
        } else if (t instanceof JCEnhancedForLoop loop) {
            add(loop);
            add(loop.expr);
        } else if (t instanceof JCSynchronized s) {
            add(s);
            add(s.lock);
        } else if (t instanceof JCSwitch s) {
            add(s);
            addSelector(s.selector);
        } else if (t instanceof JCSwitchExpression s) {
            add(s);
            addSelector(s.selector);
        } else if (t instanceof JCTry s) {
            for (var r: s.resources) add(r); // the implicit call of close()
        } else if (t instanceof JCAssert || t instanceof JCRecordPattern) {
            add(t);
        } else if (t instanceof JCExpression e && mayThrow(e)) {
            add(e);
        }
        super.scan(t);
    }

    /** The selector of a switch, which may be null */
    private void addSelector(JCExpression selector) {
        if (selector.type == null || !selector.type.isPrimitive()) {
            add(selector);
            add(TreeInfo.skipParens(selector));
        }
    }

    private boolean mayThrow(JCExpression e) {
        // Any boxed value might be unboxed
        if (e.type != null && !e.type.isPrimitive() && isBoxed(e)) return true;
        if (e instanceof JCMethodInvocation || e instanceof JCArrayAccess || e instanceof JCMemberReference) return true;
        if (e instanceof JCNewClass) return !thrown.contains(e);
        if (e instanceof JCNewArray a) return a.dims != null && a.dims.nonEmpty();
        if (e instanceof JCFieldAccess fa) {
            return fa.sym != null && fa.sym.kind == Kinds.Kind.VAR && (fa.sym.flags() & Flags.STATIC) == 0 && !isThis(fa.selected);
        }
        if (e instanceof JCBinary b) return isDivision(b.getTag());
        if (e instanceof JCAssignOp b) return isDivision(b.getTag().noAssignOp());
        if (e instanceof JCTypeCast c) {
            return c.type == null || c.expr.type == null || isBoxed(c.expr)
                    || (!c.type.isPrimitive() && !types.isSubtype(c.expr.type, c.type));
        }
        return false;
    }

    private boolean isBoxed(JCExpression e) {
        // A type name also has a type, but is not a value
        var sym = TreeInfo.symbol(e);
        if (sym != null && (sym.kind == Kinds.Kind.TYP || sym.kind == Kinds.Kind.PCK)) return false;
        return !types.unboxedType(e.type).hasTag(TypeTag.NONE);
    }

    private static boolean isDivision(JCTree.Tag tag) { return tag == JCTree.Tag.DIV || tag == JCTree.Tag.MOD; }

    private static boolean isThis(JCExpression e) {
        Name n = TreeInfo.name(TreeInfo.skipParens(e));
        return n != null && (n == n.table.names._this || n == n.table.names._super);
    }
}
