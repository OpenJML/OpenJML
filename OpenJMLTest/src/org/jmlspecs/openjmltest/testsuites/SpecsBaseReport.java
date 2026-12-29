package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNull;

import java.util.List;

import org.jmlspecs.openjmltest.JmlTestSuite;
import org.junit.Test;

/** Tests of SpecsBase's report of the differences between a 'declared' file and the members actually missing */
public class SpecsBaseReport extends JmlTestSuite {

    static final List<String> known = List.of("a()", "b(int)", "unspecified c()");

    @Test
    public void noDifference() {
        assertNull(SpecsBase.describeDifferences(known, known));
        assertNull(SpecsBase.describeDifferences(List.of(), List.of()));
    }

    @Test
    public void undeclared() {
        assertEquals("\n  not declared in the .jml:\n    class D\n    d()",
                SpecsBase.describeDifferences(known, List.of("a()", "b(int)", "class D", "d()", "unspecified c()")));
    }

    @Test
    public void unspecified() {
        assertEquals("\n  declared in the .jml without a specification:\n    d()",
                SpecsBase.describeDifferences(known, List.of("a()", "b(int)", "unspecified c()", "unspecified d()")));
    }

    @Test
    public void obsolete() {
        assertEquals("\n  obsolete entries in 'declared', to be removed:\n    a()\n    unspecified c()",
                SpecsBase.describeDifferences(known, List.of("b(int)")));
    }

    /** b(int) has gained a declaration, but no specification */
    @Test
    public void declaredButUnspecified() {
        assertEquals("\n  declared in the .jml without a specification:\n    b(int)"
                + "\n  obsolete entries in 'declared', to be removed:\n    b(int)",
                SpecsBase.describeDifferences(known, List.of("a()", "unspecified b(int)", "unspecified c()")));
    }
}
