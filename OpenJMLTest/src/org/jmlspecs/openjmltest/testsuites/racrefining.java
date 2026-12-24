package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.RacBase;
import org.junit.*;

/** Runtime checking of refining statement specifications (#1279): requires on entry, ensures on normal
 * completion, and returns, throws, breaks and continues where control leaves the block, after any finally
 * blocks inside it (an absent clause is false). A failed check is reported and the program then takes
 * the exit it was taking. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class racrefining extends RacBase {

    @Override
    public void setUp() throws Exception {
        ignoreNotes = false;
        super.setUp();
        addOptions("--code-math=java", "--spec-math=java");
        addOptions("-jmltesting");
        addOptions("--rac-show-source=line"); // reports carry their positions, which are compared
    }

    @Test
    public void testBRC() {
        // all four exit clauses; the block completes normally (formerly racnew.testBRC, which expected a
        // not-implemented warning)
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String ... args) {
                    while (true) {
                      //@ refining
                      //@   returns true;
                      //@   throws true;
                      //@   continues false;
                      //@   breaks true;
                      {}
                      break;
                    }
                    System.out.println("END");
                  }
                }
                """
                ,"END"
                );
    }

    // ---- requires, ensures

    @Test
    public void testRequires() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { m(1); m(0); System.out.println("END"); }
                  static void m(int i) {
                    //@ refining
                    //@   requires i > 0;
                    { System.out.println("IN " + i); }
                  }
                }
                """
                ,"IN 1"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"IN 0"
                ,"END"
                );
    }

    @Test
    public void testEnsures() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { m(1); m(0); System.out.println("END"); }
                  static void m(int i) {
                    //@ refining
                    //@   ensures i > 1;
                    { i = i + 1; }
                    System.out.println("AFTER " + i);
                  }
                }
                """
                ,"AFTER 2"
                ,"/tt/TestJava.java:6: JML postcondition is false"
                ,"AFTER 1"
                ,"END"
                );
    }

    @Test
    public void testEnsuresOld() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { m(1); m(5); System.out.println("END"); }
                  static void m(int i) {
                    //@ refining
                    //@   ensures i == \\old(i) + 1;
                    { if (i < 3) i = i + 1; else i = i + 2; }
                  }
                }
                """
                ,"/tt/TestJava.java:6: JML postcondition is false"
                ,"END"
                );
    }

    @Test
    public void testExceptionalBehavior() {
        // an exceptional_behavior case may not complete normally
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { m(1); System.out.println("END"); }
                  static void m(int i) {
                    //@ refining exceptional_behavior
                    //@   throws true;
                    { i = i + 1; }
                    System.out.println("AFTER " + i);
                  }
                }
                """
                ,"/tt/TestJava.java:7: JML postcondition is false"
                ,"/tt/TestJava.java:5: Associated declaration: /tt/TestJava.java:7:"
                ,"AFTER 2"
                ,"END"
                );
    }

    // ---- returns

    @Test
    public void testReturns() {
        // a failed returns check is reported at the return, which still returns its value
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(5)); System.out.println(m(1)); System.out.println(m(0)); }
                  static int m(int i) {
                    //@ refining
                    //@   returns \\result > 1;
                    { if (i > 0) return i; }
                    return 0;
                  }
                }
                """
                ,"5"
                ,"/tt/TestJava.java:7: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:6: Associated declaration: /tt/TestJava.java:7:"
                ,"1"
                ,"0"
                );
    }

    @Test
    public void testReturnsAbsent() {
        // without a returns clause the block may not return
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(5)); }
                  static int m(int i) {
                    //@ refining
                    //@   ensures true;
                    { if (i > 0) return i; }
                    return 0;
                  }
                }
                """
                ,"/tt/TestJava.java:7: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:5: Associated declaration: /tt/TestJava.java:7:"
                ,"5"
                );
    }

    @Test
    public void testReturnsVoid() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  static int k;
                  public static void main(String... args) { m(5); System.out.println(k); m(-5); System.out.println(k); }
                  static void m(int i) {
                    //@ refining
                    //@   returns k > 0;
                    { k = i; if (i != 0) return; }
                    k = 100;
                  }
                }
                """
                ,"5"
                ,"/tt/TestJava.java:8: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"-5"
                );
    }

    @Test
    public void testReturnsAfterFinally() {
        // the returns clause sees the state after the finally block inside the refining block
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  static int k;
                  public static void main(String... args) { System.out.println(m(5)); System.out.println(k); }
                  static int m(int i) {
                    //@ refining
                    //@   returns k == 2 && \\result == i;
                    { try { k = 1; return i; } finally { k = 2; } }
                  }
                }
                """
                ,"5"
                ,"2"
                );
    }

    @Test
    public void testFinallyReplacesReturn() {
        // a break in a finally block replaces the return in progress: the breaks clause applies, not returns
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(5)); }
                  @SuppressWarnings("finally")
                  static int m(int i) {
                    while (true) {
                      //@ refining
                      //@   returns false;
                      //@   breaks i == 6;
                      { try { return i; } finally { i++; break; } }
                    }
                    return -i;
                  }
                }
                """
                ,"-6"
                );
    }

    // ---- breaks, continues

    @Test
    public void testBreaks() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(new int[]{1,2,-3,4})); System.out.println(m(new int[]{1,2,0,4})); }
                  static int m(int[] a) {
                    int k = 0;
                    while (k < a.length) {
                      //@ refining
                      //@   breaks a[k] < 0;
                      //@   ensures true;
                      { if (a[k] <= 0) break; k++; }
                    }
                    return k;
                  }
                }
                """
                ,"2"
                ,"/tt/TestJava.java:10: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:10:"
                ,"2"
                );
    }

    @Test
    public void testBreaksLabeled() {
        // the break leaves the inner loop and the refining block to the outer loop
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(3)); System.out.println(m(7)); }
                  static int m(int n) {
                    int c = 0;
                    outer: for (int i = 0; i < 10; i++) {
                      //@ refining
                      //@   breaks outer: c < 5;
                      { for (int j = 0; j < 10; j++) { c++; if (c == n) break outer; } }
                    }
                    return c;
                  }
                }
                """
                ,"3"
                ,"/tt/TestJava.java:9: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"7"
                );
    }

    @Test
    public void testBreaksAbsent() {
        // a break whose target is inside the block is not an exit; one to the enclosing loop is forbidden
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(2)); }
                  static int m(int n) {
                    int k = 0;
                    while (true) {
                      //@ refining
                      //@   ensures true;
                      { for (;;) { k++; if (k > n) break; } if (k > 0) break; }
                    }
                    return k;
                  }
                }
                """
                ,"/tt/TestJava.java:9: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:9:"
                ,"3"
                );
    }

    @Test
    public void testContinues() {
        // the continue goes on with the loop after the check; \\old is the state before the block
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(4)); }
                  static int m(int n) {
                    int k = 0;
                    int s = 0;
                    while (k < n) {
                      //@ refining
                      //@   continues k == \\old(k) + 1;
                      //@   ensures false;
                      { k++; if (k == 2) k++; s += k; continue; }
                    }
                    return s;
                  }
                }
                """
                ,"/tt/TestJava.java:11: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:11:"
                ,"8"
                );
    }

    // ---- throws

    @Test
    public void testThrows() {
        // the exception still propagates after a failed throws check
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    try { m(5); } catch (RuntimeException e) { System.out.println("CAUGHT " + e.getMessage()); }
                    try { m(-5); } catch (RuntimeException e) { System.out.println("CAUGHT " + e.getMessage()); }
                  }
                  static void m(int i) {
                    //@ refining
                    //@   throws i > 0;
                    { throw new RuntimeException("X" + i); }
                  }
                }
                """
                ,"CAUGHT X5"
                ,"/tt/TestJava.java:8: JML signals condition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:8:"
                ,"CAUGHT X-5"
                );
    }

    @Test
    public void testThrowsAbsent() {
        // without a throws clause no Exception may leave the block; one thrown by a called method counts
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    try { m("A"); } catch (RuntimeException e) { System.out.println("CAUGHT " + e.getClass().getSimpleName()); }
                  }
                  static void t(String s) { throw new IllegalStateException(s); }
                  static void m(String s) {
                    //@ refining
                    //@   ensures true;
                    { t(s); }
                  }
                }
                """
                ,"/tt/TestJava.java:8: JML signals condition is false"
                ,"CAUGHT IllegalStateException"
                );
    }

    @Test
    public void testThrowsType() {
        // with throws (E e) P only an E may leave, and it must satisfy P
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    for (int i = 0; i < 3; i++)
                      try { m(i); } catch (RuntimeException e) { System.out.println("CAUGHT " + e.getClass().getSimpleName()); }
                  }
                  static void m(int i) {
                    //@ refining
                    //@   throws (IllegalArgumentException e) e.getMessage() != null;
                    {
                      if (i == 0) throw new IllegalArgumentException("A");
                      if (i == 1) throw new IllegalArgumentException();
                      throw new IllegalStateException("B");
                    }
                  }
                }
                """
                ,"CAUGHT IllegalArgumentException"
                ,"/tt/TestJava.java:8: JML signals condition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:8:"
                ,"CAUGHT IllegalArgumentException"
                ,"/tt/TestJava.java:8: JML signals condition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:8:"
                ,"CAUGHT IllegalStateException"
                );
    }

    @Test
    public void testThrowsError() {
        // an Error leaving the block is not constrained
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    try { m(); } catch (Error e) { System.out.println("CAUGHT " + e.getMessage()); }
                  }
                  static void m() {
                    //@ refining
                    //@   ensures true;
                    { throw new Error("E"); }
                  }
                }
                """
                ,"CAUGHT E"
                );
    }

    @Test
    public void testFinallySwallowsException() {
        // a return in a finally block replaces the exception in progress: returns applies, not throws
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(5)); }
                  @SuppressWarnings("finally")
                  static int m(int i) {
                    //@ refining
                    //@   returns \\result == i;
                    { try { throw new RuntimeException(); } finally { return i; } }
                  }
                }
                """
                ,"5"
                );
    }

    // ---- nesting, exported declarations

    @Test
    public void testNested() {
        // a return leaving both blocks is checked against each block's clause, inner first;
        // a break leaving only the inner block is checked only against its clause
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(1)); System.out.println(m(2)); }
                  static int m(int i) {
                    //@ refining
                    //@   returns \\result == 2;
                    {
                      L: {
                        //@ refining
                        //@   returns \\result > 0;
                        //@   breaks L: false;
                        { if (i == 1) return i; if (i == 2) break L; }
                      }
                      return 2;
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:12: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:6: Associated declaration: /tt/TestJava.java:12:"
                ,"1"
                ,"/tt/TestJava.java:12: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:11: Associated declaration: /tt/TestJava.java:12:"
                ,"2"
                );
    }

    @Test
    public void testExportedDeclaration() {
        // a declaration exported from the refining statements is in scope, and assigned, after them
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(new int[]{3,-1})); }
                  static int m(int[] a) {
                    int s = 0;
                    for (int k = 0; k < a.length; k++) {
                      //@ refining : v;
                      //@   breaks a[k] < 0;
                      //@   ensures v == a[k];
                      //@ begin
                      int v = a[k];
                      if (v < 0) break;
                      //@ end
                      s += v;
                    }
                    return s;
                  }
                }
                """
                ,"3"
                );
    }

    @Test
    public void testExportedDeclarations() {
        // every exported declaration is in scope after the statements, not only the first
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) { m(3); }
                  static void m(int i) {
                    //@ refining : a, b;
                    //@   ensures a == i && b == 2 * i;
                    //@ begin
                    int a = i;
                    int b = 2 * i;
                    //@ end
                    System.out.println(a + " " + b);
                  }
                }
                """
                ,"3 6"
                );
    }

    @Test
    public void testLambda() {
        // checked in a lambda body (#1285); an exported declaration stays in scope
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    Runnable r = () -> {
                      //@ refining
                      //@   ensures false;
                      { System.out.println("IN"); }
                      //@ refining : a;
                      //@   ensures a < 0;
                      //@ begin
                      int a = 5;
                      //@ end
                      System.out.println("A " + a);
                    };
                    r.run();
                  }
                }
                """
                ,"IN"
                ,"/tt/TestJava.java:6: JML postcondition is false"
                ,"/tt/TestJava.java:9: JML postcondition is false"
                ,"A 5"
                );
    }

    @Test
    public void testLambdaReturns() {
        // a return leaving a refining statement in a lambda is checked against its returns clause, \result being
        // the lambda's value, and then leaves the lambda with that value
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntUnaryOperator;
                public class TestJava {
                  public static void main(String... args) {
                    IntUnaryOperator op = i -> {
                      //@ refining
                      //@   returns \\result > 1;
                      { if (i > 0) return i; }
                      return 0;
                    };
                    System.out.println(op.applyAsInt(5));
                    System.out.println(op.applyAsInt(1));
                    System.out.println(op.applyAsInt(0));
                  }
                }
                """
                ,"5"
                ,"/tt/TestJava.java:8: JML returns, breaks or continues condition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"1"
                ,"0"
                );
    }

    @Test
    public void testLambdaInRefining() {
        // a return inside a lambda defined in a refining statement does not leave that statement
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntSupplier;
                public class TestJava {
                  public static void main(String... args) { System.out.println(m(4)); }
                  static int m(int i) {
                    int k;
                    //@ refining
                    //@   ensures k == i + 1;
                    {
                      IntSupplier s = () -> { return i; };
                      k = s.getAsInt() + 1;
                    }
                    return k;
                  }
                }
                """
                ,"5"
                );
    }

    @Test
    public void testLambdaThrows() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    Runnable r = () -> {
                      //@ refining
                      //@   throws args.length > 0;
                      { throw new RuntimeException("X"); }
                    };
                    try { r.run(); } catch (RuntimeException e) { System.out.println("CAUGHT " + e.getMessage()); }
                  }
                }
                """
                ,"/tt/TestJava.java:5: JML signals condition is false"
                ,"/tt/TestJava.java:6: Associated declaration: /tt/TestJava.java:5:"
                ,"CAUGHT X"
                );
    }
}
