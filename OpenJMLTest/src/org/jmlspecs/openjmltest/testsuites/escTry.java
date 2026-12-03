package org.jmlspecs.openjmltest.testsuites;
import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

// ESC of try/catch/finally control flow (#489)
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escTry extends EscBase {

    @Override
    public void setUp() throws Exception {
        super.setUp();
    }

    // return vs finally; nested finally (guards for existing behavior)
    @Test public void testReturnFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int k;
                    //@ ensures \\result == 1;
                    public int m1() { int x = 1; try { return x; } finally { x = 2; } }
                    //@ ensures \\result == 2;
                    public int m2() { try { return 1; } finally { return 2; } }
                    //@ signals_only \\nothing;
                    //@ ensures \\result == 3;
                    public int m3() { try { throw new RuntimeException(); } finally { return 3; } }
                    //@ assignable k;
                    //@ ensures \\result == 0 && k == 11;
                    public int m4() { int c = 0; try { try { return c; } finally { c += 1; } } finally { c += 10; k = c; } }
                    //@ signals_only IllegalStateException;
                    public void m5() { try { throw new IllegalArgumentException(); } finally { throw new IllegalStateException(); } }
                }
                """
                );
    }

    // A labeled break out of a try executes the finally block
    @Test public void testLabeledBreakFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result == 10;
                    public int m(int c) {
                        out: { try { if (c == c) break out; c = 5; } finally { c = 10; } }
                        return c;
                    }
                    //@ ensures \\result == 0;
                    public int bad(int c) {
                        c = 0;
                        out: { try { if (c == c) break out; } finally { c = 10; } }
                        return c;
                    }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:8:) in method bad",9
                ,"/tt/TestJava.java:8: verify: Associated declaration: /tt/TestJava.java:12:",9
                );
    }

    // An unlabeled break out of a try in a loop executes the finally block
    @Test public void testBreakFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result == 10;
                    public int m() {
                        int c = 0;
                        //@ loop_invariant c == 0;
                        while (true) { try { break; } finally { c = 10; } }
                        return c;
                    }
                }
                """
                );
    }

    // Breaks through two finally blocks execute both, innermost first
    @Test public void testBreakNestedFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result == 12;
                    public int m(int c) {
                        c = 0;
                        out: { try { try { if (c == c) break out; } finally { c = 1; } } finally { c = c + 11; } }
                        return c;
                    }
                    //@ ensures \\result == 1;
                    public int inner(int c) {
                        c = 0;
                        try { in: { try { if (c == c) break in; } finally { c = 1; } } } finally { c = c * 1; }
                        return c;
                    }
                }
                """
                );
    }

    // A continue out of a try executes the finally block
    @Test public void testContinueFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result == 3;
                    public int m() {
                        int c = 0;
                        //@ loop_invariant 0 <= i <= 3 && c == i;
                        //@ decreases 3 - i;
                        for (int i = 0; i < 3; i++) { try { continue; } finally { c++; } }
                        return c;
                    }
                    //@ ensures \\result == 3;
                    public int labeled() {
                        int c = 0;
                        outer:
                        //@ loop_invariant 0 <= i <= 3 && c == i;
                        //@ decreases 3 - i;
                        for (int i = 0; i < 3; i++) {
                            //@ loop_invariant j == 0 && c == i;
                            //@ decreases 1 - j;
                            for (int j = 0; j < 1; j++) { try { continue outer; } finally { c++; } }
                        }
                        return c;
                    }
                }
                """
                );
    }

    // Break out of a switch, from a catch block, overridden by a return in finally; later try statements unaffected
    @Test public void testBreakFinallyMisc() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result == 7;
                    public int sw(int k) {
                        int c = 0;
                        switch (k) { default: try { c = 1; if (k == k) break; c = 2; } finally { c = 7; } }
                        return c;
                    }
                    //@ ensures \\result == 9;
                    public int fromCatch(int c) {
                        out: { try { throw new RuntimeException(); } catch (RuntimeException e) { c = 1; if (c == 1) break out; } finally { c = 9; } }
                        return c;
                    }
                    //@ ensures \\result == 5;
                    public int finallyReturns(int c) {
                        out: { try { if (c == c) break out; } finally { return 5; } }
                    }
                    //@ ensures \\result == 3;
                    public int thenTry(int c) {
                        c = 0;
                        out: { try { if (c == 0) break out; } finally { c = 1; } }
                        try { c = c + 2; } finally { }
                        return c;
                    }
                    // a break that stays inside the finally block keeps the pending return
                    //@ ensures \\result == 8;
                    public int breakInsideFinally(int c) {
                        try { return 8; } finally { while (true) { break; } }
                    }
                    //@ signals_only IllegalStateException;
                    public void breakInsideFinallyKeepsException(int c) {
                        try { throw new IllegalStateException(); } finally { in: { if (c == c) break in; } }
                    }
                    //@ ensures \\result == 4;
                    public int discardThenTry(int c) {
                        c = 0;
                        out: { try { if (c == 0) throw new RuntimeException(); } finally { break out; } }
                        try { c = 4; } finally { }
                        return c;
                    }
                }
                """
                );
    }

    // A finally block that throws prevents the break from completing
    @Test public void testBreakThrowingFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ signals_only RuntimeException;
                    //@ ensures false;
                    public void m(int c) {
                        out: { try { if (c == c) break out; } finally { throw new RuntimeException(); } }
                    }
                }
                """
                );
    }

    // A break in a finally block discards the pending exception
    @Test public void testBreakInFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ signals_only \\nothing;
                    //@ ensures \\result == 1;
                    public int m(int c) {
                        out: { try { if (c == c) throw new RuntimeException(); } finally { break out; } }
                        return 1;
                    }
                }
                """
                );
    }

    // A break out of a try-with-resources body closes the resource
    @Test public void testBreakClosesResource() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static int flag;
                    public static class R implements AutoCloseable {
                        //@ public normal_behavior pure
                        public R() {}
                        //@ also public normal_behavior assignable TestJava.flag; ensures TestJava.flag == 1;
                        public void close() { TestJava.flag = 1; }
                    }
                    //@ assignable flag;
                    public void m() {
                        flag = 0;
                        out: try (R r = new R()) { if (flag == 0) break out; }
                        //@ assert flag == 1;
                    }
                }
                """
                );
    }

    // An implicit exception in a catch block is not caught by a sibling catch clause
    @Test public void testImplicitExceptionInCatch() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int m(int /*@ nullable */ [] a) {
                        try { throw new IllegalStateException(); }
                        catch (IllegalStateException e) { return a.length; }
                        catch (NullPointerException e) { return -2; }
                    }
                    //@ ensures a == null ==> \\result == -1;
                    public int ok(int /*@ nullable */ [] a) {
                        try { return a.length; } catch (NullPointerException e) { return -1; }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (PossiblyNullDeReference) in method m",51
                );
    }

    // An implicit exception in a finally block is not caught by the try's catch clauses
    @Test public void testImplicitExceptionInFinally() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int m(int /*@ nullable */ [] a) {
                        int r = 0;
                        try { r = 1; } catch (NullPointerException e) { r = 2; } finally { r = a.length; }
                        return r;
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (PossiblyNullDeReference) in method m",81
                );
    }

    // Implicit exceptions in a try-with-resources body are reported (the translation's rethrowing catch catches nothing)
    @Test public void testImplicitExceptionInResourceBody() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static class R implements AutoCloseable {
                        //@ public normal_behavior pure
                        public R() {}
                        //@ also public normal_behavior assignable \\nothing;
                        public void close() {}
                    }
                    public void m(int /*@ nullable */ [] a) { try (R r = new R()) { int x = a.length; } }
                    //@ ensures a == null ==> \\result == -1;
                    public int ok(int /*@ nullable */ [] a) { try (R r = new R()) { return a.length; } catch (NullPointerException e) { return -1; } }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (PossiblyNullDeReference) in method m",78
                );
    }
}
