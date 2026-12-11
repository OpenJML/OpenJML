package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** Static checking of returns, throws, breaks and continues clauses in refining specifications (#867).
 * Non-summary branch: an exit from the block must satisfy its clause (an absent clause is false);
 * summary branch: the code after the block may rely only on the clauses. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escrefining extends EscBase {

    @Override
    public void setUp() throws Exception {
        super.setUp();
        addOptions("--nullable-by-default");
        addOptions("--code-math=bigint", "--spec-math=bigint");
    }

    @Test
    public void testRequiresAssumed() {
        // the non-summary branch assumes the refining precondition before the statements
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   requires i > 0;
                    //@   assignable i;
                    //@   ensures i > 1;
                    { i = i + 1; }
                  }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Precondition) in method m", 11
                );
    }

    // ---- returns

    @Test
    public void testReturns() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ ensures \\result >= 0;
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 0;
                    { if (i > 0) return i; }
                    return 0;
                  }
                }
                """
                );
    }

    @Test
    public void testReturnsFalse() {
        // the return does not satisfy the returns clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 1;
                    { if (i > 0) return i; }
                    return 0;
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:5:) in method m", 18
                ,"/tt/TestJava.java:5: verify: Associated declaration: /tt/TestJava.java:6:", 11
                );
    }

    @Test
    public void testReturnsAbsent() {
        // without a returns clause the block may not return
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    //@ refining
                    //@   ensures true;
                    { if (i > 0) return i; }
                    return 0;
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:4:) in method m", 18
                ,"/tt/TestJava.java:4: verify: Associated declaration: /tt/TestJava.java:6:", 9
                );
    }

    @Test
    public void testReturnsNoExpression() {
        // returns; permits any return
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   returns;
                    { if (i > 0) return; }
                  }
                }
                """
                );
    }

    @Test
    public void testReturnsSummary() {
        // the method's postcondition relies only on the returns clause: \\result > 0 is not enough for \\result > 1
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ ensures \\result > 1;
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 0;
                    { if (i > 1) return i; }
                    return 2;
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:3:) in method m", 11
                ,"/tt/TestJava.java:3: verify: Associated declaration: /tt/TestJava.java:6:", 7
                );
    }

    @Test
    public void testReturnsThroughFinally() {
        // the returns predicate is evaluated where the block is left, after the finally block has run
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int k;
                  //@ assignable k;
                  public static void m(int i) {
                    //@ refining
                    //@   assignable k;
                    //@   returns k == 2;
                    { try { k = 1; if (i > 0) return; } finally { k = 2; } }
                  }
                }
                """
                );
    }

    @Test
    public void testReturnsThroughFinallyFalse() {
        // k == 1 holds at the return, but not where the block is left, after the finally block
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int k;
                  //@ assignable k;
                  public static void m(int i) {
                    //@ refining
                    //@   assignable k;
                    //@   returns k == 1;
                    { try { k = 1; if (i > 0) return; } finally { k = 2; } }
                  }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:8:) in method m", 31
                ,"/tt/TestJava.java:8: verify: Associated declaration: /tt/TestJava.java:9:", 11
                );
    }

    @Test
    public void testReturnsFinallySummary() {
        // the method's postcondition relies on the returns clause, which must hold after the finally block;
        // evaluated at the return instead, it would hold, and the summary would wrongly prove k == 1
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int k;
                  //@ assignable k;
                  //@ ensures k == 1;
                  public static void m(int i) {
                    //@ refining
                    //@   assignable k;
                    //@   returns k == 1;
                    //@   ensures false;
                    { k = 1; try { if (i == i) return; } finally { k = 2; } }
                  }
                }
                """
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:9:) in method m", 32
                ,"/tt/TestJava.java:9: verify: Associated declaration: /tt/TestJava.java:11:", 11
                );
    }

    @Test
    public void testReturnsOld() {
        // \\old in a returns clause refers to the state before the block
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    i = i + 1;
                    //@ refining
                    //@   returns \\result == \\old(i) + 1;
                    { i = i + 1; return i; }
                  }
                }
                """
                );
    }

    // ---- breaks and continues

    @Test
    public void testBreaks() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ requires a != null;
                  public static int m(int[] a) {
                    int k = 0;
                    //@ loop_invariant 0 <= k <= a.length;
                    //@ loop_decreases a.length - k;
                    while (k < a.length) {
                      //@ refining
                      //@   breaks a[k] == 0;
                      { if (a[k] == 0) break; }
                      k++;
                    }
                    //@ assert k == a.length || a[k] == 0;
                    return k;
                  }
                }
                """
                );
    }

    @Test
    public void testBreaksFalse() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    while (true) {
                      //@ refining
                      //@   breaks i > 1;
                      { if (i > 0) break; }
                      i++;
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:6:) in method m", 20
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:7:", 13
                );
    }

    @Test
    public void testBreaksAbsent() {
        // a break out of the block needs a breaks clause for its target
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    outer: while (true) {
                      while (true) {
                        //@ refining
                        //@   breaks;
                        { if (i > 0) break outer; break; }
                      }
                      i++;
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:6:) in method m", 22
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:8:", 13
                );
    }

    @Test
    public void testBreaksLabeled() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    outer: while (true) {
                      while (true) {
                        //@ refining
                        //@   breaks outer: i > 10;
                        //@   breaks i == 5;
                        { if (i > 10) break outer; if (i == 5) break; }
                        i++;
                      }
                      //@ assert i == 5;
                      i = 6;
                    }
                    //@ assert i > 10;
                    return i;
                  }
                }
                """
                );
    }

    @Test
    public void testBreaksSwitch() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    int r = 0;
                    switch (i) {
                      case 1:
                        //@ refining
                        //@   assignable r;
                        //@   breaks r == 1;
                        { r = 1; break; }
                      default:
                        r = 2;
                    }
                    //@ assert r == 1 || r == 2;
                    return r;
                  }
                }
                """
                );
    }

    @Test
    public void testBreaksInside() {
        // a break whose target is inside the block needs no clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   ensures true;
                    { while (true) { if (i > 0) break; i++; } }
                  }
                }
                """
                );
    }

    @Test
    public void testContinues() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    outer: for (int j = 0; j < 10; j++) {
                      for (int k = 0; k < 10; k++) {
                        //@ refining
                        //@   continues k == 3;
                        //@   continues outer: k == 4;
                        //@   ensures k != 3 && k != 4;
                        { if (k == 3) continue; if (k == 4) continue outer; }
                        //@ assert k != 3 && k != 4;
                      }
                    }
                  }
                }
                """
                );
    }

    @Test
    public void testContinuesFalse() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    for (int k = 0; k < 10; k++) {
                      //@ refining
                      //@   continues k == 3;
                      { if (k < 4) continue; }
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:6:) in method m", 20
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:7:", 13
                );
    }

    // ---- throws

    @Test
    public void testThrows() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ signals (IllegalArgumentException e) i < 0;
                  //@ signals_only IllegalArgumentException;
                  public static void m(int i) {
                    //@ refining
                    //@   throws \\exception instanceof IllegalArgumentException && i < 0;
                    { if (i < 0) throw new IllegalArgumentException(); }
                  }
                }
                """
                );
    }

    @Test
    public void testThrowsFalse() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ signals_only IllegalArgumentException;
                  public static void m(int i) {
                    //@ refining
                    //@   throws (IllegalArgumentException e) i < -1;
                    { if (i < 0) throw new IllegalArgumentException(); }
                  }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (ExceptionalPostcondition: /tt/TestJava.java:6:) in method m", 9
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:5:", 11
                );
    }

    @Test
    public void testThrowsOtherType() {
        // with throws (E e) P, an exception that is not an E may not leave the block, as the summary throws only an E
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ signals_only RuntimeException;
                  public static void m(int i) {
                    //@ refining
                    //@   throws (IllegalArgumentException e) true;
                    { if (i < 0) throw new IllegalStateException(); }
                  }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (ExceptionalPostcondition: /tt/TestJava.java:6:) in method m", 9
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:5:", 11
                );
    }

    @Test
    public void testThrowsAbsent() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   ensures true;
                    { if (i < 0) throw new IllegalArgumentException(); }
                  }
                }
                """
                ,"/tt/TestJava.java:4: verify: The prover cannot establish an assertion (ExceptionalPostcondition) in method m", 9
                );
    }

    @Test
    public void testThrowsCaughtInside() {
        // an exception caught inside the block needs no clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   ensures true;
                    { try { if (i < 0) throw new IllegalArgumentException(); } catch (IllegalArgumentException e) {} }
                  }
                }
                """
                );
    }

    @Test
    public void testThrowsSummary() {
        // the handler relies only on the throws clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    try {
                      //@ refining
                      //@   throws (IllegalArgumentException e) i < 0;
                      { if (i < 0) throw new IllegalArgumentException(); }
                    } catch (IllegalArgumentException e) {
                      //@ assert i < 0;
                    } catch (RuntimeException e) {
                      //@ assert false;
                    }
                  }
                }
                """
                );
    }

    @Test
    public void testThrowsFromCall() {
        // an exception from a called method that leaves the block needs a throws clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ signals_only RuntimeException;
                  public static void g(int i) {}
                  //@ signals_only RuntimeException;
                  public static void m(int i) {
                    //@ refining
                    //@   ensures true;
                    { g(i); }
                  }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (ExceptionalPostcondition) in method m", 9
                );
    }

    @Test
    public void testThrowsError() {
        // an Error leaving the block is unconstrained (#1191)
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    //@ refining
                    //@   ensures true;
                    { if (i < 0) throw new Error(); }
                  }
                }
                """
                );
    }

    @Test
    public void testExceptionalBehavior() {
        // an exceptional_behavior case does not complete normally: m1's block must not, and after m2's
        // block nothing is reachable
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ signals_only IllegalArgumentException;
                  public static void m1(int i) {
                    //@ refining
                    //@   exceptional_behavior
                    //@   throws (IllegalArgumentException e) true;
                    { if (i < 0) throw new IllegalArgumentException(); }
                  }
                  //@ signals_only IllegalArgumentException;
                  public static void m2(int i) {
                    //@ refining
                    //@   exceptional_behavior
                    //@   throws (IllegalArgumentException e) true;
                    { if (i == i) throw new IllegalArgumentException(); }
                    //@ assert false;
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:6:) in method m1", 56
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:8:", 11
                );
    }

    @Test
    public void testNotImplemented() {
        // exit clauses are not yet used in a lambda body or in a nested {| |} case
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void m(int i) {
                    Runnable r = () -> {
                      //@ refining
                      //@   returns;
                      { if (i > 0) return; }
                    };
                    //@ refining
                    //@   {| requires i > 0; returns; also requires i <= 0; |}
                    { }
                  }
                }
                """
                ,"/tt/TestJava.java:6: warning: Not implemented for static checking: refining statement specification in a lambda expression", 13
                ,"/tt/TestJava.java:10: warning: Not implemented for static checking: returns clause in a nested refining specification case", 30
                );
    }

    // ---- nesting

    @Test
    public void testNested() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ ensures \\result > 0;
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 0;
                    {
                      //@ refining
                      //@   returns \\result > 5;
                      { if (i > 5) return i; }
                      if (i > 0) return i;
                    }
                    return 1;
                  }
                }
                """
                );
    }

    @Test
    public void testNestedFalse() {
        // a return from the inner block's summary also leaves the outer block, so must satisfy its clause
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 6;
                    {
                      //@ refining
                      //@   returns \\result > 5;
                      { if (i > 6) return i; }
                      if (i > 6) return i;
                    }
                    return 1;
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:5:) in method m", 13
                ,"/tt/TestJava.java:5: verify: Associated declaration: /tt/TestJava.java:8:", 11
                );
    }

    @Test
    public void testJumpFirst() {
        // a refining statement may begin with, or be, a jump
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ requires i > 0;
                  public static int m(int i) {
                    //@ refining
                    //@   returns \\result > 0;
                    { return i; }
                  }
                  public static void n(int i) {
                    while (true) {
                      //@ refining
                      //@   breaks i > 0;
                      break;
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (AbruptPostcondition: /tt/TestJava.java:12:) in method n", 7
                ,"/tt/TestJava.java:12: verify: Associated declaration: /tt/TestJava.java:13:", 13
                );
    }

    @Test
    public void testExportedDeclarations() {
        // every exported declaration is in scope after the statements, not only the first (#1279)
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ requires 0 < i < 1000;
                  public static void m(int i) {
                    //@ refining : a, b;
                    //@   ensures a == i && b == 2 * i;
                    //@ begin
                    int a = i;
                    int b = 2 * i;
                    //@ end
                    //@ assert b == 2 * a;
                  }
                }
                """
                );
    }
}
