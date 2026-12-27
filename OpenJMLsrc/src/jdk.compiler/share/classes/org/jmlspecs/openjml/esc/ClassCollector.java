package org.jmlspecs.openjml.esc;

import java.lang.reflect.Method;
import java.util.*;

import org.jmlspecs.openjml.JmlTree.*;
import org.jmlspecs.openjml.visitors.JmlTreeScanner;
import org.jmlspecs.openjml.JmlSpecs;
import org.jmlspecs.openjml.ext.SetStatement;
import org.jmlspecs.openjml.ext.StatementExprExtensions;

import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.code.Symbol.*;
import com.sun.tools.javac.code.Type;
import com.sun.tools.javac.code.Type.MethodType;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.TreeInfo;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.util.Context;

/** This class collects all mentions of classes within the ASTs scanned. */
class ClassCollector extends JmlTreeScanner {
    
    /** Static method that is the entry point to the functionality the collector */
    public static /*@ non_null pure */ ClassCollector collect(/*@ non_null */JmlClassDecl cd, /*@ nullable */JmlMethodDecl md, Context context) {
        ClassCollector collector = new ClassCollector();
        collector.context = context;
        collector.doMethods = false;
        collector.scan(cd);
        if (md != null) {
            collector.doMethods = true;
            collector.scan(md);
        }
        return collector;
    }
    // FIXME - change to collecting TypeSymbol
    
    Context context;
    boolean doMethods;
    
    // Insertion order, so that per-class axioms come out in the same order in every run (#1238)
    public final Set<ClassSymbol> classes = new LinkedHashSet<ClassSymbol>();
    
    public ClassCollector() {
        // scan all the specifications as well
        scanMode = AST_SPEC_MODE;
    }
    
    // FIXME - what about generic type variables
    protected void save(Type tt) {
        if (tt != null && tt.getTag() != TypeTag.VOID && tt.getTag() != TypeTag.BOT && !tt.isPrimitive() && tt.tsym instanceof ClassSymbol && !(tt instanceof MethodType)) {
            ClassSymbol c = (ClassSymbol)tt.tsym;
            classes.add(c);
        }
    }
    
    protected void save(Symbol sym) {
        if (sym instanceof ClassSymbol) save(sym.type);
    }
    
    // Note - we do not include parent classes and interfaces
    @Override
    public void visitClassDef(JCClassDecl tree) {
        save(tree.sym);
        super.visitClassDef(tree);
//        scan(tree.mods);
//        scan(tree.typarams);
//        scan(tree.extending);
//        scan(tree.implementing);
//        if (doMethods) scan(tree.defs);
        Symbol encl = tree.sym.owner;
        while (encl instanceof Symbol.MethodSymbol){
            encl = encl.owner;
        }
        if (encl instanceof ClassSymbol) {
            save(encl);
        }
    }
    
    public void visitAnnotation(JCAnnotation tree) {
        // Don't record the annotation or things it depends on, since we do not reason about them
    }

    
    @Override
    public void visitMethodDef(JCMethodDecl tree) {
        var that = (JmlMethodDecl)tree;
    	if (!doMethods) return;
    	JmlSpecs.MethodSpecs ms = JmlSpecs.instance(context).getAttrSpecs(that.sym);
    	// ms might be null if the method has no explicit specs and has not been given default or inferred
    	// specs -- constructors for anonymous methods, for example
    	if (ms != null) scan(ms.mods);
        super.visitMethodDef(that);
        if (ms != null) scan(ms.cases);
    }

    
    @Override
    public void visitVarDef(JCVariableDecl tree) {
        save(tree.sym.type);
        super.visitVarDef(tree);
    }
    
    @Override
    public void visitIdent(JCIdent tree) {
        save(tree.type);
        super.visitIdent(tree);
    }
    
    @Override
    public void visitLiteral(JCLiteral tree) {
        save(tree.type);
        super.visitLiteral(tree);
    }
    
    @Override
    public void visitSelect(JCFieldAccess tree) {
        save(tree.type);
        super.visitSelect(tree);
    }
    
    @Override
    public void visitJmlStatementExpr(JmlStatementExpr tree) {
        if (tree.clauseType == StatementExprExtensions.useClause) {
            // skip
        } else {
            super.visitJmlStatementExpr(tree);
        }
    }
    
    @Override
    public void visitJmlStatement(JmlStatement tree) {
        if (tree.clauseType == SetStatement.setClause) {
            if (tree.statement instanceof JCTree.JCExpressionStatement exec) {
                JCExpression expr = exec.expr;
                if (expr.type.getTag() == TypeTag.VOID
                    && expr instanceof JCTree.JCMethodInvocation apply
                    && JmlSpecs.instance(context).isSpecOKMethod((Symbol.MethodSymbol)TreeInfo.symbolFor(apply.meth))) {
                    // skip
                    return;
                }
            }
        }
        super.visitJmlStatement(tree);
    }
    
    @Override
    public void visitJmlMethodInvocation(JmlMethodInvocation tree) {
        save(tree.type);
        super.visitJmlMethodInvocation(tree);
    }
    
    Set<Symbol.MethodSymbol> methodsVisited = new HashSet<>();
    
    @Override
    public void visitApply(JCMethodInvocation tree) {
        save(tree.type);

        super.visitApply(tree);

        Symbol sym = (tree.meth instanceof JCIdent) ? ((JCIdent)tree.meth).sym
                : (tree.meth instanceof JCFieldAccess) ? ((JCFieldAccess)tree.meth).sym : null;
        JmlSpecs.MethodSpecs mspecs = null;
        if (sym instanceof Symbol.MethodSymbol msym) {
            if (methodsVisited.add(msym)) {
                mspecs = JmlSpecs.instance(context).getAttrSpecs(msym);
                if (mspecs != null) scan(mspecs.cases);
            }
        }
    }

    @Override
    public void visitTypeCast(JCTypeCast tree) {
        save(tree.type);
        super.visitTypeCast(tree);
    }

    @Override
    public void visitTypeTest(JCInstanceOf tree) {
        save(tree.pattern.type); // FIXME - is this correct?
        super.visitTypeTest(tree);
    }
    
    // FIXME - generic visitType... methods

}