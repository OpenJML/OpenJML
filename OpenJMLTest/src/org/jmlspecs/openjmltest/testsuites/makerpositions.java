package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

import java.util.ArrayList;

import org.jmlspecs.openjml.JmlTree;
import org.jmlspecs.openjml.JmlTree.JmlMethodClauseExpr;
import org.jmlspecs.openjml.visitors.JmlTreeCopier;
import org.jmlspecs.openjmltest.ParseBase;
import org.junit.After;
import org.junit.Before;
import org.junit.Test;

import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCParens;
import com.sun.tools.javac.util.Name;
import com.sun.tools.javac.util.Names;

/** Positions given by at(...) on JmlTree.Maker.fixedPosInstance are not changed by nested at()
 *  calls in the arguments of the factory call; the shared instance keeps javac's behavior (Issue #905). */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class makerpositions extends ParseBase {

    JmlTree.Maker M;
    Name x;
    java.util.function.Consumer<String> savedReporter;
    boolean savedUseShared;

    @Override @Before
    public void setUp() throws Exception {
        super.setUp();
        postOptions();
        M = JmlTree.Maker.fixedPosInstance(context);
        x = Names.instance(context).fromString("x");
        savedReporter = JmlTree.Maker.posMismatchReporter;
        savedUseShared = JmlTree.Maker.useSharedPos;
        JmlTree.Maker.posMismatchReporter = null;
        JmlTree.Maker.useSharedPos = false;
    }

    @After
    public void restore() {
        JmlTree.Maker.posMismatchReporter = savedReporter;
        JmlTree.Maker.useSharedPos = savedUseShared;
    }

    @Test
    public void testNestedAt() {
        JCParens t = M.at(10).Parens(M.at(20).Ident(x));
        assertEquals(10, t.pos);
        assertEquals(20, t.expr.pos);
    }

    @Test
    public void testSharedInstanceUnchanged() {
        var shared = JmlTree.Maker.instance(context);
        assertNotSame(shared, M);
        assertSame(shared, shared.at(10));
        JCParens t = shared.at(10).Parens(shared.at(20).Ident(x));
        assertEquals(20, t.pos);
    }

    @Test
    public void testSharedPositionKept() {
        var shared = JmlTree.Maker.instance(context);
        M.at(42);
        assertEquals(42, shared.Ident(x).pos);
        shared.at(50);
        assertEquals(50, M.Ident(x).pos);
    }

    @Test
    public void testNestedJmlNode() {
        JmlMethodClauseExpr c = M.at(10).JmlMethodClauseExpr("requires", null, M.at(30).Ident(x));
        assertEquals(10, c.pos);
    }

    @Test
    public void testStatementForm() {
        M.at(5);
        assertEquals(5, M.Ident(x).pos);
        M.at(7).Ident(x);
        assertEquals(7, M.pos);
        assertEquals(7, M.Ident(x).pos);
    }

    @Test
    public void testCopier() {
        String src = "public class A {\n  //@ requires x + y > 0;\n  void m(int x, int y) {}\n}";
        JmlMethodClauseExpr c = null;
        for (JCTree t: parseCompilationUnit(src)) if (t instanceof JmlMethodClauseExpr cl) { c = cl; break; }
        assertNotNull(c);
        assertEquals(src.indexOf("requires"), c.pos);
        JmlMethodClauseExpr cc = JmlTreeCopier.copy(M, c);
        assertEquals(c.pos, cc.pos);
        assertEquals(c.expression.pos, cc.expression.pos);
    }

    @Test
    public void testReporter() {
        var reports = new ArrayList<String>();
        JmlTree.Maker.posMismatchReporter = reports::add;
        M.at(10).Parens(M.at(10).Ident(x));
        assertEquals(0, reports.size());
        M.at(10).Parens(M.at(20).Ident(x));
        assertEquals(1, reports.size());
        String r = reports.get(0);
        assertTrue(r, r.contains("makerpositions.testReporter") && r.contains("Parens") && r.contains("old=20 new=10"));
    }

    @Test
    public void testUseSharedPos() {
        JmlTree.Maker.useSharedPos = true;
        JCParens t = M.at(10).Parens(M.at(20).Ident(x));
        assertEquals(20, t.pos);
    }
}
