package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.RacBase;
import org.junit.*;

/** Runtime checking inside lambda bodies (#1338): JML statements in a lambda body are checked and executed;
 * a return leaves the lambda, not the enclosing method. Refining statements in lambdas are in racrefining. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class racLambda extends RacBase {

    @Override
    public void setUp() throws Exception {
        ignoreNotes = false;
        super.setUp();
        addOptions("--code-math=java", "--spec-math=java");
        addOptions("-jmltesting");
        addOptions("--rac-show-source=line");
    }

    @Test
    public void testAssert() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    Runnable r = () -> {
                      //@ assert args.length > 5;
                      System.out.println("IN");
                    };
                    r.run();
                    System.out.println("END");
                  }
                }
                """
                ,"/tt/TestJava.java:5: JML assertion is false"
                ,"IN"
                ,"END"
                );
    }

    @Test
    public void testGhost() {
        // ghost declarations and set statements are executed
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    Runnable r = () -> {
                      //@ ghost int g = 1;
                      //@ set g = g + 4;
                      //@ assert g == 5;
                      //@ assert g == 6;
                      System.out.println("IN");
                    };
                    r.run();
                  }
                }
                """
                ,"/tt/TestJava.java:8: JML assertion is false"
                ,"IN"
                );
    }

    @Test
    public void testReturnValue() {
        // a return leaves the lambda with its value; the enclosing method's postcondition is checked at its own return
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntUnaryOperator;
                public class TestJava {
                  public static void main(String... args) {
                    System.out.println(m(3));
                    System.out.println(m(-3));
                  }
                  //@ ensures \\result == 2*x + 1;
                  static int m(int x) {
                    IntUnaryOperator op = y -> {
                      //@ assert y > 0;
                      if (y > 100) return 0;
                      return 2*y;
                    };
                    return op.applyAsInt(x) + 1;
                  }
                }
                """
                ,"7"
                ,"/tt/TestJava.java:11: JML assertion is false"
                ,"-5"
                );
    }

    @Test
    public void testResultInMethod() {
        // the lambda's return does not set the method's result; the method's own check fails
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntSupplier;
                public class TestJava {
                  public static void main(String... args) {
                    System.out.println(m(3));
                  }
                  //@ ensures \\result == 1;
                  static int m(int x) {
                    IntSupplier s = () -> { return x; };
                    int k = s.getAsInt();
                    return k;
                  }
                }
                """
                ,"/tt/TestJava.java:8: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"/tt/TestJava.java:5: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:5:"
                ,"3"
                );
    }

    @Test
    public void testExpressionLambda() {
        // an expression body that needs a check becomes a block
        addOptions("--code-math=safe");
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntUnaryOperator;
                public class TestJava {
                  public static void main(String... args) {
                    IntUnaryOperator op = y -> y + 1;
                    System.out.println(op.applyAsInt(Integer.MAX_VALUE));
                    Runnable r = () -> System.out.println("R " + (Integer.MAX_VALUE + args.length + 1));
                    r.run();
                  }
                }
                """
                ,"/tt/TestJava.java:5: JML result of numeric operation is out of range of the target type"
                ,"-2147483648"
                ,"/tt/TestJava.java:7: JML result of numeric operation is out of range of the target type"
                ,"R -2147483648"
                );
    }

    @Test
    public void testLoopInvariant() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    Runnable r = () -> {
                      int s = 0;
                      //@ maintaining s == 0;
                      for (int i = 0; i < 2; i++) s += 1;
                      System.out.println("S " + s);
                    };
                    r.run();
                  }
                }
                """
                ,"/tt/TestJava.java:6: JML loop invariant is false at end of loop body"
                ,"/tt/TestJava.java:6: JML assumed loop invariant is false at beginning of loop body"
                ,"/tt/TestJava.java:6: JML loop invariant is false at end of loop body"
                ,"/tt/TestJava.java:6: JML assumed loop invariant is false at beginning of loop body"
                ,"/tt/TestJava.java:6: JML loop invariant is false after exiting loop"
                ,"S 2"
                );
    }

    @Test
    public void testNested() {
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntSupplier;
                public class TestJava {
                  int f = 4;
                  public static void main(String... args) {
                    new TestJava().m(2);
                  }
                  void m(int x) {
                    Runnable r = () -> {
                      IntSupplier s = () -> {
                        //@ assert x + f == 7;
                        return x + f;
                      };
                      int v = s.getAsInt();
                      //@ assert v == 7;
                      System.out.println("V " + v);
                    };
                    r.run();
                  }
                }
                """
                ,"/tt/TestJava.java:11: JML assertion is false"
                ,"/tt/TestJava.java:15: JML assertion is false"
                ,"V 6"
                );
    }

    @Test
    public void testOuterFinally() {
        // a return in a lambda defined in a try block does not run the method's finally handling
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntSupplier;
                public class TestJava {
                  public static void main(String... args) {
                    System.out.println(m());
                  }
                  //@ ensures \\result == 5;
                  static int m() {
                    int v;
                    try {
                      IntSupplier s = () -> { return 2; };
                      v = s.getAsInt() + 3;
                    } finally {
                      System.out.println("FINALLY");
                    }
                    return v;
                  }
                }
                """
                ,"FINALLY"
                ,"5"
                );
    }

    @Test
    public void testThrow() {
        // an exception leaving the lambda is not one of the enclosing method's exits until it leaves the method
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    m();
                    System.out.println("END");
                  }
                  //@ signals_only \\nothing;
                  static void m() {
                    Runnable r = () -> { throw new IllegalStateException(); };
                    try { r.run(); } catch (IllegalStateException e) { System.out.println("CAUGHT"); }
                  }
                }
                """
                ,"CAUGHT"
                ,"END"
                );
    }

    @Test
    public void testFieldInitializer() {
        // a lambda initializing a non-null field is emitted once (#1339); null initialization is still reported
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.IntSupplier;
                public class TestJava {
                  static Runnable R = () -> { //@ assert false;
                    System.out.println("static field"); };
                  int k = 3;
                  IntSupplier s = () -> { //@ assert k == 1;
                    return k; };
                  static Object N = nul();
                  static /*@ nullable */ Object nul() { return null; }
                  public static void main(String... args) {
                    R.run();
                    System.out.println(new TestJava().s.getAsInt());
                  }
                }
                """
                // the reports for N are as before #1339
                ,"/tt/TestJava.java:9: JML non-null field is null"
                ,"/tt/TestJava.java:9: JML null initialization of non_null variable N"
                ,"/tt/TestJava.java:9: JML static initialization may be incorrect: non-null static field has null value: N"
                ,"/tt/TestJava.java:4: JML assertion is false"
                ,"static field"
                ,"/tt/TestJava.java:7: JML assertion is false"
                ,"3"
                ,"/tt/TestJava.java:9: JML non-null field is null"
                );
    }

    @Test
    public void testStatementKinds() {
        // assume, check, show, ghost declarations and set, and choose behave as in a method body
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ ghost static int g;
                  public static void main(String... args) {
                    Runnable r = () -> {
                      int x = args.length;
                      //@ assume x > 3;
                      //@ check x > 4;
                      //@ show x;
                      //@ choose { x == 0 -> set g = 1; or x != 0 -> set g = 2; }
                      //@ assert g == 1;
                      //@ assert g == 2;
                      System.out.println("done " + x);
                    };
                    r.run();
                  }
                }
                """
                ,"/tt/TestJava.java:7: JML assumption is false"
                ,"/tt/TestJava.java:8: JML assertion is false"
                ,"LABEL JMLSHOW_1 = 0"
                ,"/tt/TestJava.java:12: JML assertion is false"
                ,"done 0"
                );
    }

    @Test
    public void testCaptures() {
        // lambdas capturing an enhanced-for variable, a loop-body local and a static-initializer local
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.*;
                public class TestJava {
                  static /*@ nullable */ Runnable sr;
                  static { int z = 2; sr = () -> { //@ assert z == 3;
                     System.out.println("static block " + z); }; }
                  public static void main(String... args) {
                    List<Runnable> rs = new ArrayList<>();
                    for (String s : List.of("a", "bb")) {
                      rs.add(() -> { //@ assert s.length() == 1;
                         System.out.println("for " + s); });
                    }
                    int[] arr = {1, 2};
                    //@ maintaining 0 <= i && i <= 2;
                    for (int i = 0; i < 2; i++) {
                      int v = arr[i];
                      rs.add(() -> { //@ assert v > 1;
                         System.out.println("v " + v); });
                    }
                    for (Runnable r : rs) r.run();
                    sr.run();
                  }
                }
                """
                ,"for a"
                ,"/tt/TestJava.java:10: JML assertion is false"
                ,"for bb"
                ,"/tt/TestJava.java:17: JML assertion is false"
                ,"v 1"
                ,"v 2"
                ,"/tt/TestJava.java:5: JML assertion is false"
                ,"static block 2"
                );
    }
}
