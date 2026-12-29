package org.jmlspecs.openjml.esc;

import org.jmlspecs.openjml.JmlTree.JmlMethodInvocation;
import org.jmlspecs.openjml.visitors.JmlTreeScanner;

import java.util.*;

import org.jmlspecs.openjml.JmlSpecs;
import org.jmlspecs.openjml.JmlTreeUtils;
import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjml.JmlTree.*;

import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCAnnotation;
import com.sun.tools.javac.tree.JCTree.JCAssign;
import com.sun.tools.javac.tree.JCTree.JCAssignOp;
import com.sun.tools.javac.tree.JCTree.JCClassDecl;
import com.sun.tools.javac.tree.JCTree.JCLambda;
import com.sun.tools.javac.tree.JCTree.JCMethodInvocation;
import com.sun.tools.javac.tree.JCTree.JCNewClass;
import com.sun.tools.javac.tree.JCTree.JCExpression;
import com.sun.tools.javac.tree.JCTree.JCFieldAccess;
import com.sun.tools.javac.tree.JCTree.JCIdent;
import com.sun.tools.javac.tree.JCTree.JCUnary;
import com.sun.tools.javac.tree.JCTree.JCVariableDecl;
import com.sun.tools.javac.util.Context;
import com.sun.tools.javac.util.ListBuffer;
import com.sun.tools.javac.util.Log;

/** This class is a tree walker that finds everything that is the target of
 * a modification in the tree being walked: assignments, assignment-ops, 
 * increment and decrement operators, fields specified as modified by a
 * method call.
 */
// FIXME - is the tree already in reduced BasicBlock form?
public class TargetFinder extends JmlTreeScanner {
    
    private Context context;
    private ListBuffer<JCExpression> vars;
    private List<Symbol.VarSymbol> nestedLocals = new ArrayList<>();
    
    public TargetFinder(Context context) { this.context = context; }
    
    /** Finds variables in the given JCTree, adding them to the list that is the 
     * second argument; the second argument is returned.
     */
    public static /*@Nullable*/ListBuffer<JCExpression> findVars(JCTree that, /*@Nullable*/ListBuffer<JCExpression> v, java.util.List<Symbol.VarSymbol> locals, Context context) {
        if (that == null) return v;
        TargetFinder vf = new TargetFinder(context);
        return vf.find(that,v,locals);
    }
    
    /** Finds variables in the given JCTrees, adding them to the list that is the 
     * second argument; the second argument is returned.
     */
    public static ListBuffer<JCExpression> findVars(Iterable<? extends JCTree> list, /*@Nullable*/ListBuffer<JCExpression> v, java.util.List<Symbol.VarSymbol> locals, Context context) {
        TargetFinder vf = new TargetFinder(context);
        return vf.find(list,v,locals);
    }
    
    /** Finds variables in the given JCTrees, adding them to the list that is the 
     * second argument; the second argument is returned.
     */
    public ListBuffer<JCExpression> find(Iterable<? extends JCTree> list, /*@Nullable*/ListBuffer<JCExpression> v, java.util.List<Symbol.VarSymbol> locals) {
        if (v == null) vars = new ListBuffer<JCExpression>();
        else vars = v;
        for (JCTree t: list) t.accept(this);
        locals.addAll(nestedLocals);
        return vars;
    }
    
    /** Finds variables in the given JCTrees, adding them to the list that is the 
     * second argument; the second argument is returned.
     */
    public ListBuffer<JCExpression> find(JCTree that, ListBuffer<JCExpression> v, java.util.List<Symbol.VarSymbol> locals) {
        if (that == null) return v;
        if (v == null) vars = new ListBuffer<JCExpression>();
        else vars = v;
        that.accept(this);
        locals.addAll(nestedLocals);
        return vars;
    }
    
    @Override
    public void visitAssign(JCAssign that) {
        super.visitAssign(that);
        if (that.lhs instanceof JCIdent id && nestedLocals.contains(id.sym)) return;
        vars.add(that.lhs);
    }
    
    @Override
    public void visitAssignop(JCAssignOp that) {
        super.visitAssignop(that);
        if (that.lhs instanceof JCIdent id && nestedLocals.contains(id.sym)) return;
        vars.add(that.lhs);
    }
    
    @Override
    public void visitUnary(JCUnary that) {
        super.visitUnary(that);
        JCTree.Tag op = that.getTag();
        if (that.arg instanceof JCIdent id && nestedLocals.contains(id.sym)) return;
        if (op == JCTree.Tag.POSTDEC || op == JCTree.Tag.POSTINC ||
                op == JCTree.Tag.PREINC || op == JCTree.Tag.PREDEC)
            vars.add(that.getExpression());
    }
    
    @Override
    public void visitAnnotation(JCAnnotation tree) {
        //scan(tree.annotationType);
        //scan(tree.args);
    }
    
    /** Method calls and object creations in the walked trees, outside lambda and class bodies (#1293) */
    public List<JCExpression> calls = new ArrayList<>();

    /** Locals declared in the walked trees whose initializer is an object or array creation */
    public Set<Symbol.VarSymbol> freshLocals = new HashSet<>();

    private int nestedBodies = 0;

    @Override
    public void visitApply(JCMethodInvocation that) {
        super.visitApply(that);
        if (nestedBodies == 0 && !(that instanceof JmlMethodInvocation)) calls.add(that);
    }

    @Override
    public void visitNewClass(JCNewClass that) {
        scan(that.encl);
        scan(that.args);
        if (nestedBodies == 0) calls.add(that);
        nestedBodies++;
        try { scan(that.def); } finally { nestedBodies--; }
    }

    @Override
    public void visitLambda(JCLambda that) {
        nestedBodies++;
        try { super.visitLambda(that); } finally { nestedBodies--; }
    }

    @Override
    public void visitClassDef(JCClassDecl that) {
        nestedBodies++;
        try { super.visitClassDef(that); } finally { nestedBodies--; }
    }

    @Override
    public void visitVarDef(JCVariableDecl that) {
        nestedLocals.add(that.sym);
        scan(that.init);
        if (that.init instanceof JCNewClass || that.init instanceof JCTree.JCNewArray) freshLocals.add(that.sym);
    }

    /** The havoc statements in the walked trees (#1444) */
    public List<JmlStatementHavoc> havocs = new ArrayList<>();

    @Override
    public void visitJmlStatementHavoc(JmlStatementHavoc that) {
        havocs.add(that);
    }
}
