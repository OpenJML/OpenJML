package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.RacBase;

import org.junit.*;

/** These tests exercise the RAC checking.  They compile a test class 
 * using RAC and then execute the resulting program, catching that
 * programs output.  All the tests here have valid JML - they are testing
 * whether the RAC translations work correctly.
 * @author David R. Cok
 *
 */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class racnew extends RacBase {

    @Override
    public void setUp() throws Exception {
        //noCollectDiagnostics = true; print = true;
        ignoreNotes = false;  // FIXME - change notes to warnings; get rid of ignoreNotes
        super.setUp();
        addOptions("--code-math=java","--spec-math=java");  // FIXME - errors if we use bigint math
        addOptions("-jmltesting");
        addOptions("--rac-show-source=line");
    }

    /** Basic Hello World test, with no RAC tests triggered */
    @Test public void testJava() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        System.out.println("HELLO WORLD");
                    }
                }
                """
                ,"HELLO WORLD"
                );
    }

    /** Basic Hello World test, with no RAC tests triggered */
    @Test public void testJavaExit() {
        expectedRACExit = 5;
        addOptions("--rac-show-source=none");
        helpRacText("tt.TestJavaExit",
                """
                package tt;
                public class TestJavaExit {
                    public static void main(String[] args) {
                        System.exit(5);
                    }
                }
                """
                ,"verify: JML diverges assertion is false"
                ,"verify: Associated declaration: $SPECS/java/lang/System.jml:425:"
                );
    }

    /** Basic Hello World test, with no RAC tests triggered */
    @Test public void testJavaNull() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                    }
                }
                """
                );
    }

    /** Simple test of output from a JML set statement */
    @Test public void testJML() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        //@ ghost int i = 0;
                        //@ set i = 1;
                        //@ set System.out.println(i);
                        System.out.println("END");
                    }
                }
                """
                ,"1"
                ,"END"
                );
    }

    /** JML assert statement failure */
    @Test public void testAssertion() {
        helpRacText("tt.TestAssert",
                """
                package tt;
                public class TestAssert {
                    public static void main(String[] args) {
                        //@ assert false;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/TestAssert.java:4: JML assertion is false"
                ,"END"
                );
    }

    /** JML labeled assert statement failure */
    @Test public void testAssertion2() {
        helpRacText("tt.TestAssert",
                """
                package tt;
                public class TestAssert {
                    public static void main(String[] args) {
                        //@ assert false: "ABC";
                        System.out.println("END");
                    }
                }
                """
                ,"ABC"
                ,"END"
                );
    }

    /** Tests that an optional argument on a JML assert is converted to a String and is what is printed as an error message */
    @Test public void testAssertion3() {
        helpRacText("tt.TestAssert",
                """
                package tt;
                public class TestAssert {
                    public static void main(String[] args) {
                        //@ assert false: (int)args.length;
                        System.out.println("END");
                    }
                }
                """
                ,"0"
                ,"END"
                );
    }

    /** Tests that an optional argument on a JML assert is converted to a String and is what is printed as an error message */
    @Test public void testAssertion3a() {
        helpRacText("tt.TestAssert",
                """
                package tt;
                public class TestAssert {
                    public static void main(String[] args) {
                        //@ assert true: args.length;
                        System.out.println("END");
                    }
                }
                """
                ,"END"
                );
    }

    /** Assumption failure */
    @Test public void testAssumption() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        //@ assume false;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/TestJava.java:4: JML assumption is false"
                ,"END"
                );
    }

    /** Labeled assumption failure */
    @Test public void testAssumption2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        //@ assume false: "DEF";
                        System.out.println("END");
                    }
                }
                """
                ,"DEF"
                ,"END"
                );
    }

    /** Failed unreachable statement */
    @Test public void testUnreachable() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        //@ unreachable;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/TestJava.java:4: JML unreachable statement reached"
                ,"END"
                );
    }

    /** Successful precondition */
    @Test public void testPrecondition() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0);
                        System.out.println("END");
                    }
                    /*@ requires i == 0; */
                    static void m(int i) {}
                }
                """
                ,"END"
                );
    }

    /** Failed precondition */
    @Test public void testPrecondition2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0);
                        System.out.println("END");
                    }
                    /*@ requires i != 0; */
                    static public void m(int i) {}
                }
                """
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:7: JML precondition is false"
                ,"END"
                );
    }

    /** Failed precondition */
    @Test public void testPrecondition3() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        m(-1);
                        m(0);
                        System.out.println("END");
                    }
                    /*@ requires i > 0; */
                    /*@ requires i < 0; */
                    static public void m(int i) {}
                }
                """
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:11: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:9: JML precondition is false"
                ,"/tt/TestJava.java:5: JML precondition is false"
                ,"/tt/TestJava.java:11: Associated declaration: /tt/TestJava.java:5:"
                ,"/tt/TestJava.java:9: JML precondition is false"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"/tt/TestJava.java:11: Associated declaration: /tt/TestJava.java:6:"
                ,"/tt/TestJava.java:9: JML precondition is false"
                ,"END"
                );
    }

    
    @Test public void testNonnullPrecondition() {
        addOptions("--rac-show-source=source");
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null,1);
                        //@ print "END";
                    }
                    /*@ requires true; */
                    static public void m(/*@non_null*/ Object o, int i) {
                    }
                }
                """
                ,"/tt/TestJava.java:4: verify: JML precondition is false"
                ,"        m(null,1);"
                ,"         ^"
                ,"/tt/TestJava.java:4: verify: JML actual argument may not be null: o in tt.TestJava.m(Object,int)"
                ,"        m(null,1);"
                ,"          ^"
                ,"/tt/TestJava.java:8: verify: Associated declaration: /tt/TestJava.java:4:"
                ,"    static public void m(/*@non_null*/ Object o, int i) {"
                ,"                       ^"
                ,"/tt/TestJava.java:7: JML precondition is false"
                ,"    /*@ requires true; */"
                ,"        ^"
                ,"/tt/TestJava.java:8: verify: JML actual argument may not be null: o in tt.TestJava.m(Object,int)"
                ,"    static public void m(/*@non_null*/ Object o, int i) {"
                ,"                                              ^"
                ,"END"
                );
    }
    
    @Test public void testNonnullPrecondition2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null,1);
                        //@ print "END";
                    }
                    static public void m(/*@ non_null*/ Object o, int i) {}
                }
                """
                ,"/tt/TestJava.java:4: verify: JML precondition is false"
                ,"/tt/TestJava.java:4: verify: JML actual argument may not be null: o in tt.TestJava.m(Object,int)"
                ,"/tt/TestJava.java:7: verify: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:7: verify: JML precondition is false"
                ,"/tt/TestJava.java:7: verify: JML actual argument may not be null: o in tt.TestJava.m(Object,int)"
                ,"END"
                );
    }

    /** The first null argument for a non-null formal is named (#1066) */
    @Test public void testNonnullPrecondition3() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m("a",null,null);
                        //@ print "END";
                    }
                    static public void m(/*@ non_null*/ Object o, /*@ nullable*/ Object p, /*@ non_null*/ Object q) {}
                }
                """
                ,"/tt/TestJava.java:4: verify: JML precondition is false"
                ,"/tt/TestJava.java:4: verify: JML actual argument may not be null: q in tt.TestJava.m(Object,Object,Object)"
                ,"/tt/TestJava.java:7: verify: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:7: verify: JML precondition is false"
                ,"/tt/TestJava.java:7: verify: JML actual argument may not be null: q in tt.TestJava.m(Object,Object,Object)"
                ,"END"
                );
    }

    /** A lambda argument for a non-null formal is not copied into the failure report (#1066) */
    @Test public void testNonnullPreconditionLambda() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        System.out.println(ap(y -> y + 1, 1));
                        System.out.println(ap(null, 1));
                        //@ print "END";
                    }
                    static public int ap(/*@ non_null*/ java.util.function.IntUnaryOperator f, int x) { return f == null ? 0 : f.applyAsInt(x); }
                }
                """
                ,"2"
                ,"/tt/TestJava.java:5: verify: JML precondition is false"
                ,"/tt/TestJava.java:5: verify: JML actual argument may not be null: f in tt.TestJava.ap(java.util.function.IntUnaryOperator,int)"
                ,"/tt/TestJava.java:8: verify: Associated declaration: /tt/TestJava.java:5:"
                ,"/tt/TestJava.java:8: verify: JML precondition is false"
                ,"/tt/TestJava.java:8: verify: JML actual argument may not be null: f in tt.TestJava.ap(java.util.function.IntUnaryOperator,int)"
                ,"0"
                ,"END"
                );
    }

    /** A null argument allowed by an overridden method's nullable formal is not reported (#1066) */
    @Test public void testNonnullPreconditionOverride() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        B b = new B();
                        b.m(null);
                        //@ print "END";
                    }
                }
                class A {
                    public void m(/*@ nullable*/ Object o) {}
                }
                class B extends A {
                    @Override
                    public void m(/*@ non_null*/ Object o) {}
                }
                """
                ,"END"
                );
    }
    
    @Test public void testNonnullPostcondition() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null,1);
                        System.out.println("END");
                    }
                    static public /*@ non_null*/Object m( /*@ nullable*/Object o, int i) { return null; }
                }
                """
                ,"/tt/TestJava.java:7: verify: JML null return value from method m"
                ,"/tt/TestJava.java:7: verify: Associated declaration: /tt/TestJava.java:7:"
                ,"/tt/TestJava.java:4: verify: JML null return value from method m(java.lang.@org.jmlspecs.annotation.Nullable Object,int), checked in caller main(java.lang.String[])"
                ,"/tt/TestJava.java:7: verify: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }
    
    // TODO need multiple requires, multiple spec cases

    @Test public void testPostcondition() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static int k = 0;
                    /*@ ensures k == i; */
                    static int m(int i) { k = i; return 13; }
                }
                """
                ,"END"
                );
    }

    @Test public void testPostcondition1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static public int k = 0;
                    /*@ ensures k == 0; */
                    static public int m(int i) { k = i; return 13; }
                }
                """
                ,"/tt/TestJava.java:9: JML postcondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }

    @Test public void testPostcondition2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                      also
                        requires false;
                        ensures k == 0; */
                    static void m(int i) { k = i; }
                }
                """
                ,"END"
                );
    }

    @Test public void testPostcondition3() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                        ensures true;
                      also
                        requires false;
                        ensures k == 0; */
                    static void m(int i) { k = i; }
                }
                """
                ,"END"
                );
    }

    @Test public void testPostcondition4() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static public int k = 0;
                    /*@ requires true;
                          ensures k != i;
                        also
                          requires true;
                          ensures k == 0; */
                    static public void m(int i) { k = i; }
                }
                """
                ,"/tt/TestJava.java:13: JML postcondition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:13:"
                ,"/tt/TestJava.java:13: JML postcondition is false"
                ,"/tt/TestJava.java:12: Associated declaration: /tt/TestJava.java:13:"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:12: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }
    
    @Test public void testPostcondition5() {
        expectedRACExit = 1;
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String[] args) {
                    org.jmlspecs.runtime.Utils.useExceptions = true;
                    m(1);
                    System.out.println("END");
                  }
                  static int k = 0;
                  /*@   requires true;
                        ensures k != i;
                      also
                        requires true;
                        ensures k == 0; */
                  static void m(int i) { k = i; } }
                """
                ,"Exception in thread \"main\" org.jmlspecs.runtime.JmlAssertionError: /tt/TestJava.java:14: verify: JML postcondition is false"
                ,"/tt/TestJava.java:10: Associated declaration: /tt/TestJava.java:14:"
                ,"\tat java.base/org.jmlspecs.runtime.Utils.createException"+locA
                ,"\tat java.base/org.jmlspecs.runtime.Utils.assertionFailureL"+locB
                ,"\tat tt.TestJava.m(TestJava.java:14)"
                ,"\tat tt.TestJava.main(TestJava.java:5)"
                );
    }
    
    @Test public void testSignals() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                        signals (java.io.FileNotFoundException e) e == null; */
                    static public void m(int i) throws java.io.FileNotFoundException { throw new java.io.FileNotFoundException(); }
                }
                """
                ,"/tt/TestJava.java:9: JML signals condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML signals condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }

    // #1050: at a call site, a callee's signals (E e) P applies only to exceptions of type E, even when P folds to false
    @Test public void gitbug1050_SignalsCallSite() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1L); } catch (InterruptedException e) { System.out.println("m ok"); }
                        try { n(1L); } catch (InterruptedException e) { System.out.println("n ok"); }
                        try { bad(1L); } catch (Exception e) { System.out.println("bad caught"); }
                        System.out.println("END");
                    }
                    /*@ public behavior
                      @   signals_only IllegalArgumentException, InterruptedException;
                      @   signals (IllegalArgumentException e) x <= 0;
                      @*/
                    public static void m(long x) throws InterruptedException {
                        if (x <= 0) throw new IllegalArgumentException();
                        throw new InterruptedException();
                    }
                    /*@ public behavior
                      @   signals_only IllegalArgumentException, InterruptedException;
                      @   signals (IllegalArgumentException) x <= 0;
                      @*/
                    public static void n(long x) throws InterruptedException {
                        if (x <= 0) throw new IllegalArgumentException();
                        throw new InterruptedException();
                    }
                    /*@ public behavior
                      @   signals (IllegalArgumentException e) x <= 0;
                      @*/
                    public static void bad(long x) {
                        throw new IllegalArgumentException();
                    }
                }
                """
                ,"m ok"
                ,"n ok"
                ,"/tt/TestJava.java:28: JML signals condition is false"
                ,"/tt/TestJava.java:26: Associated declaration: /tt/TestJava.java:28:"
                ,"/tt/TestJava.java:6: JML signals condition is false"
                ,"/tt/TestJava.java:26: Associated declaration: /tt/TestJava.java:6:"
                ,"bad caught"
                ,"END"
                );
    }

    // #1050: a clause skipped for an uncompiled model method is reported once, without a stack trace
    @Test public void gitbug1050_SkippedClauseOnce() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        byte[] src = new byte[16];
                        byte[] dst = new byte[16];
                        for (int i = 0; i < 3; i++) System.arraycopy(src, 0, dst, 0, src.length);
                        System.out.println("END");
                    }
                }
                """
                ,"Skipping a specification clause because it contains an uncompiled model method: 'boolean java.util.Arrays.equalArrays"
                ,"END"
                );
    }

    @Test public void testSignals2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static public int k = 0;
                    /*@ requires true;
                        signals (java.io.FileNotFoundException e) e == null; */
                    static public void m(int i) throws Exception, java.io.FileNotFoundException { throw new java.io.FileNotFoundException(); }
                }
                """
                ,"/tt/TestJava.java:9: JML signals condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML signals condition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }

    @Test public void testSignalsOnly() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                        signals_only \\nothing; */
                    static public void m(int i) throws Exception, java.io.FileNotFoundException { throw new java.io.FileNotFoundException(); }
                }
                """
                ,"/tt/TestJava.java:9: JML unexpected exception for the signals_only clause: java.io.FileNotFoundException" // check by callee
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML unexpected exception for the signals_only clause: java.io.FileNotFoundException" // check of postcondition assumption by caller
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }

    @Test public void testSignalsOnly1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                        signals_only java.io.FileNotFoundException; */
                    static void m(int i) throws Exception, java.io.FileNotFoundException { throw new java.io.FileNotFoundException(); }
                }
                """
                ,"END"
                );
    }

    @Test public void testSignalsOnly2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                        signals_only java.io.FileNotFoundException; */
                    static void m(int i) throws Exception, java.io.FileNotFoundException { throw new Exception(); }
                }
                """
                ,"/tt/TestJava.java:9: JML unexpected exception for the signals_only clause: java.lang.Exception"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML unexpected exception for the signals_only clause: java.lang.Exception"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
    }

    @Test public void testSignalsOnlyDefault() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                    */
                    static void m(int i) throws java.io.FileNotFoundException { throw new RuntimeException(); }
                }
                """
//                ,"/tt/TestJava.java:9: JML unexpected exception for the signals_only clause"
//                ,"/tt/TestJava.java:9: Associated declaration"
//                ,"/tt/TestJava.java:4: JML unexpected exception for the signals_only clause"
//                ,"/tt/TestJava.java:9: Associated declaration"
                ,"END"
                );
    }

    @Test public void testSignalsOnlyDefault1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;
                    /*@ requires true;
                    */
                    static void m(int i) throws java.io.FileNotFoundException { throw new java.io.FileNotFoundException(); }
                }
                """
                ,"END"
                );
    }

    @Test public void testSignalsOnlyDefault2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) throws RuntimeException {
                        try { m(1); } catch (Exception e) {} System.out.println("END");
                    }
                    static int k = 0;

                    static void m(int i)
                        throws java.io.FileNotFoundException
                       { throw new RuntimeException(); }
                }
                """
//                ,"/tt/TestJava.java:8: JML unexpected exception for the signals_only clause"
//                ,"/tt/TestJava.java:8: Associated declaration"
//                ,"/tt/TestJava.java:4: JML unexpected exception for the signals_only clause"
//                ,"/tt/TestJava.java:8: Associated declaration"
                ,"END"
                );
    }

    @Test public void testResult() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static int k = 0;
                    /*@ ensures \\result == 4; */
                    static int m(int i) { return 4; }
                }
                """
                ,"END"
        );
    }

    @Test public void testResult1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1);
                        System.out.println("END");
                    }
                    static int k = 0;
                    /*@ ensures \\result == 4; */
                    static public int m(int i) {
                        return 5;
                    }
                }
                """
                ,"/tt/TestJava.java:9: JML postcondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:9:"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
        );
    }
    
    @Test public void havoc() {
        runrac = false;
        ignoreNotes = false;
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public void m() {
                    int j ;
                    //@ havoc j;
                  }
                }
                """
                ,"/tt/TestJava.java:5: Note: Not implemented for runtime assertion checking: havoc statement",9
                );
    }
    
    @Test public void testLabel() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1); m(0); System.out.println("END");
                    }
                    static int k = 0;
                    /*@ ensures (\\lbl ENS \\result == 1); */
                    static public int m(int i) { return i; }
                }
                """
                ,"LABEL ENS = true"
                ,"LABEL ENS = true"
                ,"LABEL ENS = false"
                ,"/tt/TestJava.java:8: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"LABEL ENS = false"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
        );
    }
    
    @Test public void testLabel2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1); m(0); System.out.println("END");
                    }
                    static int k = 0;
                    /*@ ensures (\\lbl ENS (\\lbl RES \\result) == 1); */
                    static public int m(int i) { return i; }
                }
                """
                ,"LABEL RES = 1"
                ,"LABEL ENS = true"
                ,"LABEL RES = 1"
                ,"LABEL ENS = true"
                ,"LABEL RES = 0"
                ,"LABEL ENS = false"
                ,"/tt/TestJava.java:8: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"LABEL RES = 0"
                ,"LABEL ENS = false"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
        );
    }
    
    @Test public void testOld() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1); m(0); System.out.println("END");
                    }
                    static public int k = 0;
                    /*@ ensures (\\lbl ENS \\old(k)) == k; */
                    static public int m(int i) { k=i; return i; }
                }
                """
                ,"LABEL ENS = 0" // k==0 at beginning of m(1)
                ,"/tt/TestJava.java:8: JML postcondition is false" // postcondition false because k is now 1
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"LABEL ENS = 0"
                ,"/tt/TestJava.java:4: JML postcondition is false" // caller check, after m(1)
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"LABEL ENS = 1" // k==1 at beginning of m(0)
                ,"/tt/TestJava.java:8: JML postcondition is false" // callee check
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"LABEL ENS = 1"
                ,"/tt/TestJava.java:4: JML postcondition is false" // caller check, after m(0)
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
        );
    }
    
    @Test public void testOld2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1); m(0); System.out.println("END");
                    }
                    static int k = 0;
                    static int m(int i) {
                        //@ assert (\\lbl AST \\old(k)) == 0;
                        k=i;
                        //@ assert (\\lbl AST2 \\old(k)) == 0;
                        //@ assert (\\lbl AST3 k) == 0;
                        return i;
                    }
                }
                """
                ,"LABEL AST = 0"
                ,"LABEL AST2 = 0"
                ,"LABEL AST3 = 1"
                ,"/tt/TestJava.java:11: JML assertion is false"
                ,"LABEL AST = 1"
                ,"/tt/TestJava.java:8: JML assertion is false"
                ,"LABEL AST2 = 1"
                ,"/tt/TestJava.java:10: JML assertion is false"
                ,"LABEL AST3 = 0"
                ,"END"
        );
    }
    
    @Test public void testOld3() {  // FIXME - \old at a label not working for RAC
        helpRacText("tt.TestJava",
                """
                package tt; public class TestJava {
                public static void main(String[] args) {
                  m(1); m(0);
                  System.out.println("END"); }
                static int k = 0;
                static int m(int i) {
                  //@ ghost int p = (\\lbl AST \\old(k));
                  k=i;
                  lab: k = 9+i;
                  //@ ghost int kk =  (\\lbl AST2 \\old(k));
                  //@ set kk = (\\lbl AST3 k);
                  //@ set kk = (\\lbl AST4 \\old(k,lab));
                  return i; } }
                """
                ,"LABEL AST = 0"  // k==0 at beginning of m(1)
                ,"LABEL AST2 = 0" // k==0 at beginning of m(1)
                ,"LABEL AST3 = 10" // k currently 10 in m(1)
                ,"LABEL AST4 = 1" // k was 1 at lab
                                  // k is 10 at exit of m(1)
                ,"LABEL AST = 10"  // so k is 10 at beginning of m(0) 
                ,"LABEL AST2 = 10" //  k is 10 at beginning of m(0)
                ,"LABEL AST3 = 9"  // k is 9 just after lab
                ,"LABEL AST4 = 0" // k was 0 (== i) at lab
                ,"END"
        );        
    }
    
    @Test public void testInformal() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(1); m(0); System.out.println("END");
                    }
                    static int k = 0;
                    static int m(int i) {
                        System.out.println(i);
                        //@ assert (i==0) <==> (* informal *);
                        return i;
                    }
                }
                """
                ,"1"
                ,"/tt/TestJava.java:9: JML assertion is false"
                ,"0"
                ,"END"
                );
    }

    @Test public void testTypeOfA() {
        helpRacText("tt.TestJava",
                """
                package tt;
                import static org.jmlspecs.lang.JML.*;
                public class TestJava {
                    public static void main(String[] args) {
                        m(new Object()); m(new String()); m(Boolean.TRUE); System.out.println("END");
                    }
                    //@ requires JML.informal("asd") && (\\lbl CLS \\erasure(\\typeof(i))) == Object.class;
                    static public void m(/*@nullable*/Object i) { System.out.println("CLASS " + i.getClass()); }
                }
                """
                ,"LABEL CLS = class java.lang.Object"
                ,"LABEL CLS = class java.lang.Object"
                ,"CLASS class java.lang.Object"
                ,"LABEL CLS = class java.lang.String"
                ,"/tt/TestJava.java:5: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:5:"
                ,"LABEL CLS = class java.lang.String"
                ,"/tt/TestJava.java:7: JML precondition is false"
                ,"CLASS class java.lang.String"
                ,"LABEL CLS = class java.lang.Boolean"
                ,"/tt/TestJava.java:5: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:5:"
                ,"LABEL CLS = class java.lang.Boolean"
                ,"/tt/TestJava.java:7: JML precondition is false"
                ,"CLASS class java.lang.Boolean"
                ,"END"
                );
    }
    
    @Test public void testTypeOf1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(new Object[1]); m(new String[2]); System.out.println("END");
                    }
                    //@ requires (\\lbl CLS \\typeof(i)) == \\type(Object);
                    static public void m(/*@nullable*/Object i) { System.out.println("CLASS " + i.getClass()); }
                }
                """
                ,"LABEL CLS = java.lang.Object[]"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"LABEL CLS = java.lang.Object[]"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"CLASS class [Ljava.lang.Object;"
                ,"LABEL CLS = java.lang.String[]"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"LABEL CLS = java.lang.String[]"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"CLASS class [Ljava.lang.String;"
                ,"END"
                );
    }
    
    @Test public void testTypeOf2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0); System.out.println("END");
                    }
                    //@ requires (\\lbl CLS \\typeof(i)) == \\type(Object);
                    static public void m(int i) {
                        //@ assert (\\lbl AST \\typeof(true)) == \\typeof(true);
                        //@ assert (\\lbl AST2 \\typeof((short)0)) != \\typeof(true);
                        //@ assert (\\lbl AST3 \\typeof((long)0)) != \\typeof(true);
                        //@ assert (\\lbl AST4 \\typeof((byte)0)) != \\typeof(true);
                        //@ assert (\\lbl AST5 \\typeof('c')) != \\typeof(true);
                        //@ assert (\\lbl AST6 \\typeof("c")) != \\typeof(true);
                        //@ assert (\\lbl AST7 \\typeof((float)0)) != \\typeof(true);
                        //@ assert (\\lbl AST8 \\typeof((double)0)) != \\typeof(true);
                    }
                }
                """
                ,"LABEL CLS = int"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"LABEL CLS = int"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"LABEL AST = boolean"
                ,"LABEL AST2 = short"
                ,"LABEL AST3 = long"
                ,"LABEL AST4 = byte"
                ,"LABEL AST5 = char"
                ,"LABEL AST6 = java.lang.String"
                ,"LABEL AST7 = float"
                ,"LABEL AST8 = double"
                ,"END"
                );
    }
    
    @Test public void testTypeOf3() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0); System.out.println("END");
                    }
                    static void m(int i) {
                        //@ assert (\\lbl AST9 \\typeof(5/0)) == \\typeof(5/0);
                        //@ assert (\\lbl AST10 \\typeof(5.0/0.0)) != \\typeof(5/0);
                    }
                }
                """
                ,"LABEL AST9 = int"
                ,"LABEL AST10 = double"
                ,"END"
                );
    }

    @Test public void testTypeOf4() {
        helpRacText("tt.TestJava",
                """
                package tt; import java.util.*; public class TestJava {
                  public static void main(String[] args) {
                    //@ set System.out.println("COMPARE " + ( \\type(LinkedList<String>) == \\type(LinkedList<Integer>)));
                    //@ set System.out.println("COMPARE " + ( \\type(HashSet<Integer>) == \\type(LinkedList<Integer>)));
                    //@ set System.out.println("COMPARE " + ( \\type(LinkedList<Integer>) == \\type(LinkedList<Integer>)));
                    System.out.println("END");
                  }
                }
                """
                ,"COMPARE false"
                ,"COMPARE false"
                ,"COMPARE true"
                ,"END"
                );
    }

    @Test public void testTypeOf4a() {
        expectedExit = 1;
        helpRacText("tt.TestJava",
                """
                package tt; import java.util.*; public class TestJava {
                  public static void main(String[] args) {
                    //@ set System.out.println("COMPARE " + ( \\type(LinkedList) == \\type(LinkedList)));
                    //@ set System.out.println("COMPARE " + ( \\type(LinkedList<?>) == \\type(LinkedList<?>)));
                    System.out.println("END");
                  }
                }
                """
                ,"/tt/TestJava.java:3: error: The argument of a \\type construct must be a fully parameterized type: LinkedList", 52
                ,"/tt/TestJava.java:3: error: The argument of a \\type construct must be a fully parameterized type: LinkedList", 73
                ,"/tt/TestJava.java:4: error: Wildcards are not allowed within \\type expressions: LinkedList<?>", 64
                ,"/tt/TestJava.java:4: error: Wildcards are not allowed within \\type expressions: LinkedList<?>", 88
                ,"END"
                );
    }

    
    // FIXME - want typeof to return a JML type with type parameter information
    @Test public void testTypeOf5() {
        helpRacText("tt.TestJava",
                """
                package tt; import java.util.*; public class TestJava {
                  public static void main(String[] args) {
                    m(new LinkedList<String>());
                    m(new LinkedList<Integer>());
                    m(new HashSet<Integer>());
                    System.out.println(\"END\");
                  }
                  //@ requires (\\lbl CLS \\typeof(i)) == ( \\type(LinkedList<Integer>) );
                  static public void m(/*@nullable*/Object i) {
                    System.out.println(\"CLASS \" + i.getClass());
                  }
                }
                """
                ,"LABEL CLS = java.util.LinkedList"
                ,"Warning: runtime type information has no type arguments: java.util.LinkedList"
//                ,"/tt/TestJava.java:3: JML precondition is false"
//                ,"/tt/TestJava.java:9: Associated declaration"
                ,"LABEL CLS = java.util.LinkedList"
                ,"Warning: runtime type information has no type arguments: java.util.LinkedList"
//                ,"/tt/TestJava.java:8: JML precondition is false"
                ,"CLASS class java.util.LinkedList"
                ,"LABEL CLS = java.util.LinkedList"
                ,"Warning: runtime type information has no type arguments: java.util.LinkedList"
                ,"LABEL CLS = java.util.LinkedList"
                ,"Warning: runtime type information has no type arguments: java.util.LinkedList"
                ,"CLASS class java.util.LinkedList"
                ,"LABEL CLS = java.util.HashSet"
                ,"/tt/TestJava.java:5: JML precondition is false"
                ,"/tt/TestJava.java:9: Associated declaration: /tt/TestJava.java:5:"
                ,"LABEL CLS = java.util.HashSet"
                ,"/tt/TestJava.java:8: JML precondition is false"
                ,"CLASS class java.util.HashSet"
                ,"END"
                );
    }
    
    @Test public void testNonnullelement() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    static int z = 0;
                    public static void main(String[] args) {
                        String[] s2null = new String[]{null,"B"};
                        String[] s2 = new String[]{"A","B"};
                        m(new Object[]{});
                        m(new String[]{"A"});
                        m(s2);
                        m(s2null);
                        //@ assert \\nonnullelements(s2,s2null);
                        //@ assert \\nonnullelements(s2,s2);
                        //@ assert \\nonnullelements(s2null,new Integer[]{5/z});
                        System.out.println("END");
                    }
                    static void m(Object[] o) {
                        //@ assert (\\lbl ELEM \\nonnullelements(o));
                    }
                }
                """
                ,"LABEL ELEM = true"
                ,"LABEL ELEM = true"
                ,"LABEL ELEM = true"
                ,"LABEL ELEM = false"
                ,"/tt/TestJava.java:17: JML assertion is false"
                ,"/tt/TestJava.java:11: JML assertion is false"
                ,"/tt/TestJava.java:13: JML Division by zero"
                ,"/tt/TestJava.java:13: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.ArithmeticException: / by zero"
                ,"END"
                );
    }
    
    @Test public void testNonnullelement2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null);
                        System.out.println("END");
                    }
                    static void m(Object /*@nullable*/[] o) {
                        //@ assert (\\lbl ELEM \\nonnullelements((\\lbl O o)));
                    }
                }
                """
                ,"LABEL O = null"
                ,"LABEL ELEM = false"
                ,"/tt/TestJava.java:8: JML assertion is false"
                ,"END"
                );
    }
    
    @Test public void testLbl() { // FIXME - same as in racnew2?
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null);
                        System.out.println("END");
                    }
                    static int i = 0;
                    static String n = "asd";
                    static void m(/*@nullable*/ Object o) {
                        //@ assert (\\lbl STRING "def") != null;
                        ++i; //@ assert (\\lbl SHORT (short)(i)) != 0;
                        ++i; //@ assert (\\lbl LONG (long)(i)) != 0;
                        ++i; //@ assert (\\lbl BYTE (byte)(i)) != 0;
                        ++i; //@ assert (\\lbl INT (int)(i)) != 0;
                        ++i; //@ assert (\\lbl FLOAT (float)(i)) != 0;
                        ++i; //@ assert (\\lbl DOUBLE (double)(i)) != 0;
                        //@ assert (\\lbl CHAR n.charAt(0)) != 0;
                        //@ assert (\\lbl BOOLEAN (i == 0)) ;
                        //@ assert (\\lbl OBJECT o) == null;
                        //@ assert (\\lbl STRING "abc") != null;
                    }
                }
                """
                ,"LABEL STRING = def"
                ,"LABEL SHORT = 1"
                ,"LABEL LONG = 2"
                ,"LABEL BYTE = 3"
                ,"LABEL INT = 4"
                ,"LABEL FLOAT = 5.0"
                ,"LABEL DOUBLE = 6.0"
                ,"LABEL CHAR = a"
                ,"LABEL BOOLEAN = false"
                ,"/tt/TestJava.java:18: JML assertion is false"
                ,"LABEL OBJECT = null"
                ,"LABEL STRING = abc"
                ,"END"
                );
    }
    
    @Test public void testLblConst() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(null);
                        System.out.println("END");
                    }
                    static int i = 0;
                    static void m(/*@ nullable */ Object o) {
                        //@ assert (\\lbl OBJECT null) == null;
                        //@ assert (\\lbl INT (int)(4)) != 0;
                        //@ assert (\\lbl SHORT (short)(1)) != 0;
                        //@ assert (\\lbl LONG (long)(2)) != 0;
                        //@ assert (\\lbl BYTE (byte)(3)) != 0;
                        //@ assert (\\lbl FLOAT (float)(5)) != 0;
                        //@ assert (\\lbl DOUBLE (double)(6)) != 0;
                        //@ assert (\\lbl CHAR 'a') != 0;
                        //@ assert (\\lbl BOOLEAN true) ;
                        //@ assert (\\lbl STRING "abc") != null;
                    }
                }
                """
                ,"LABEL OBJECT = null"
                ,"LABEL INT = 4"
                ,"LABEL SHORT = 1"
                ,"LABEL LONG = 2"
                ,"LABEL BYTE = 3"
                ,"LABEL FLOAT = 5.0"
                ,"LABEL DOUBLE = 6.0"
                ,"LABEL CHAR = a"
                ,"LABEL BOOLEAN = true"
                ,"LABEL STRING = abc"
                ,"END"
                );
    }
    
    @Test public void testLblX() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(); mm(); ma(); mg();
                        System.out.println("END");
                    }
                    static void m() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(int);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(boolean);
                        //@ set c = (\\lbl TYP2 c);
                    }
                    static void mm() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.Object);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(Object);
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\type(java.lang.String);
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\type(String);
                        //@ set c = (\\lbl TYP4 c);
                    }
                    static void ma() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.String[]);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(String[]);
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\type(java.lang.String[][]);
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\type(String[][]);
                        //@ set c = (\\lbl TYP4 c);
                    }
                    static void mg() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.Class<Integer>);
                        //@ set c = (\\lbl TYP1 c);
                        //@ ghost boolean bbb = (\\lbl TRUE Class.class == \\erasure(\\type(Class<Boolean>)));
                        //@ set c = (\\lbl TYP2 c);
                    }
                }
                """
                ,"LABEL TYP1 = int"
                ,"LABEL TYP2 = boolean"
                ,"LABEL TYP1 = java.lang.Object"
                ,"LABEL TYP2 = java.lang.Object"
                ,"LABEL TYP3 = java.lang.String"
                ,"LABEL TYP4 = java.lang.String"
                ,"LABEL TYP1 = java.lang.String[]"
                ,"LABEL TYP2 = java.lang.String[]"
                ,"LABEL TYP3 = java.lang.String[][]"
                ,"LABEL TYP4 = java.lang.String[][]"
                ,"LABEL TYP1 = java.lang.Class<java.lang.Integer>"
                ,"LABEL TRUE = true"
                ,"LABEL TYP2 = java.lang.Class<java.lang.Integer>"
                ,"END"
                );
    }
    
    @Test
    public void testTypelc() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(); mm(); ma(); mg();
                        System.out.println("END");
                    }
                    static void m() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(int);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(boolean);
                        //@ set c = (\\lbl TYP2 c);
                    }
                    static void mm() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.Object);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(Object);
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\type(java.lang.String);
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\type(String);
                        //@ set c = (\\lbl TYP4 c);
                    }
                    static void ma() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.String[]);
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\type(String[]);
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\type(java.lang.String[][]);
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\type(String[][]);
                        //@ set c = (\\lbl TYP4 c);
                    }
                    static void mg() {
                        //@ ghost \\TYPE c;
                        //@ set c = \\type(java.lang.Class<Integer>);
                        //@ set c = (\\lbl TYP1 c);
                    }
                }
                """
                ,"LABEL TYP1 = int"
                ,"LABEL TYP2 = boolean"
                ,"LABEL TYP1 = java.lang.Object"
                ,"LABEL TYP2 = java.lang.Object"
                ,"LABEL TYP3 = java.lang.String"
                ,"LABEL TYP4 = java.lang.String"
                ,"LABEL TYP1 = java.lang.String[]"
                ,"LABEL TYP2 = java.lang.String[]"
                ,"LABEL TYP3 = java.lang.String[][]"
                ,"LABEL TYP4 = java.lang.String[][]"
                ,"LABEL TYP1 = java.lang.Class<java.lang.Integer>"
                ,"END"
                );
    }

    @Test
    public void testSubtype() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(); mm();
                        System.out.println("END");
                    }
                    static Object o = new Object();
                    static Object oo = new String();
                    static Object ob = Boolean.FALSE;
                    static String s = new String();
                    static Boolean b = Boolean.TRUE;
                    static void m() {
                        //@ ghost boolean c;
                        //@ set c = o.getClass() <:= o.getClass(); // Object <:= Object  // Class
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\typeof(o) <:= \\typeof(o); // Object <:= Object // \\TYPE
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\typeof(o) <:= \\typeof(oo); // Object <:= String // \\TYPE
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\typeof(oo) <:= \\typeof(o); // String <:= Object // \\TYPE
                        //@ set c = (\\lbl TYP4 c);
                        //@ set c = \\typeof(ob) <:= \\typeof(oo); // Boolean <:= String // \\TYPE
                        //@ set c = (\\lbl TYP5 c);
                    }
                    static void mm() {
                        //@ ghost boolean c;
                        //@ set c = s.getClass() <:= b.getClass(); // String <:= Boolean // Class
                        //@ set c = (\\lbl TYP1 c);
                        //@ set c = \\typeof(s) <:= \\typeof(b); // String <:= Boolean // \\TYPE
                        //@ set c = (\\lbl TYP2 c);
                        //@ set c = \\type(int) <:= \\typeof(o); // int <:= Object // \\TYPE
                        //@ set c = (\\lbl TYP3 c);
                        //@ set c = \\type(int) <:= \\type(int); // int <:= int  // false
                        //@ set c = (\\lbl TYP4 c);
                        //@ set c = \\type(int) <:= \\type(boolean); // int <:= boolean
                        //@ set c = (\\lbl TYP5 c);
                    }
                }
                """
                ,"LABEL TYP1 = true"
                ,"LABEL TYP2 = true"
                ,"LABEL TYP3 = false"
                ,"LABEL TYP4 = true"
                ,"LABEL TYP5 = false"
                ,"LABEL TYP1 = false"
                ,"LABEL TYP2 = false"
                ,"LABEL TYP3 = false"
                ,"LABEL TYP4 = true"
                ,"LABEL TYP5 = false"
                ,"END"
                );
    }

    @Test public void testUndefined() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0); m(1); m(2); System.out.println("END");
                    }
                    //@ requires 10/i != 0;
                    //@ ensures 10/(i-1) == 0;
                    static public void m(int i) {
                        System.out.println("VALUE " + i);
                    }
                }
                """
                ,"/tt/TestJava.java:6: JML Division by zero"
                ,"JML undefined precondition - exception thrown" // FIXME - this should have a line number
                ,"java.lang.ArithmeticException: / by zero"
                ,"\tat tt.TestJava.main(TestJava.java:6)"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:6: JML Division by zero"
                ,"Runtime exception while evaluating preconditions - preconditions are undefined in JML"
                ,"java.lang.ArithmeticException: / by zero"
                ,"\tat tt.TestJava.m(TestJava.java:6)"
                ,"\tat tt.TestJava.main(TestJava.java:4)"
                ,"VALUE 0"
                ,"VALUE 1"
                ,"/tt/TestJava.java:7: JML Division by zero"
                ,"Runtime exception while evaluating postconditions - postconditions are undefined in JML"
                ,"java.lang.ArithmeticException: / by zero"
                ,"\tat tt.TestJava.m(TestJava.java:7)"
                ,"\tat tt.TestJava.main(TestJava.java:4)"
                ,"/tt/TestJava.java:7: JML Division by zero"
                ,"JML undefined postcondition - exception thrown"
                ,"java.lang.ArithmeticException: / by zero"
                ,"\tat tt.TestJava.main(TestJava.java:7)"
                ,"VALUE 2"
                ,"/tt/TestJava.java:8: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:8:"
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:7: Associated declaration: /tt/TestJava.java:4:"
                ,"END"
                );
        // FIXME - would like to make the stack traces above more helpful
    }
    
    // tests that requires clauses in the same spec case are evaluated in order as if connected by &&
    // (if not, in this case we would get an exception)
    @Test public void testUndefined2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String[] args) {
                        m(0); m(1); System.out.println("END");
                    }
                    //@ requires i != 0;
                    //@ requires 10/i == 10;
                    static public void m(int i) {
                    }
                }
                """
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:6: JML precondition is false"
                ,"END"
                );
    }
    
    @Test public void testSpecFile() {
        addMockFile("$A/tt/A.jml",
                """
                package tt;
                public class A {
                    //@ ghost public static int i = 0;
                    //@ public invariant i == 0;
                    //@ requires i == 1;
                    static public int m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    static public int m() { return 0; }
                    public static void main(String[] args) {
                        m();
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML precondition is false"
                ,"/$A/tt/A.jml:6: Associated declaration: /tt/A.java:5:"
                ,"/$A/tt/A.jml:5: JML precondition is false"
                ,"END"
                );
    }

    @Test public void testSpecFile2() {
        addMockFile("$A/tt/A.jml",
                """
                package tt;
                public class A {
                  //@ ghost static int i = 0;
                  //@ invariant i == 0;
                  //@ ensures i == 1;
                  static int m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                  static int m() {
                    //@ set i = 1;
                    return 0;
                  }
                  public static void main(String[] args) {
                    m(); System.out.println("END");
                  }
                }
                """
                ,"END"
                );
    }

    @Test public void testSpecModelMethod() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  /*@ model static pure public int mm() { return 5; } */
                  //@ ghost static public int i = 0;
                  //@ public invariant i == 0;
                  //@ ensures i == 1;
                  static public int m(); }
                """
                );
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    static public int m() {
                        //@ set i = mm();
                        return 0;
                    }
                    public static void main(String[] args) {
                        m(); System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/tt/A.jml:5: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:8: JML postcondition is false"
                ,"/$A/tt/A.jml:5: Associated declaration: /tt/A.java:8:"
                ,"END"
                );
    }

    @Test
    public void testSpecModelClass() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                /*@ model public static class AA { static public int mm() { return 5; }} */
                //@ ghost public static int i = 0;
                //@ public invariant i == 0;
                //@ ensures i == 0;
                static public int m() {
                  //@ set i = AA.mm();
                  return 0;
                }
                public static void main(String[] args) {
                  m();
                  System.out.println("END");
                } }
                """
                ,"/tt/A.java:6: verify: JML postcondition is false"  // TODO: Would like this to be line 8
                ,"/tt/A.java:5: verify: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:11: verify: JML postcondition is false"
                ,"/tt/A.java:5: verify: Associated declaration: /tt/A.java:11:"
                ,"END"
                );
    }
    
    @Test
    public void testSpecModelClass2() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  /*@ model public static class AB { static public int mm() { return 5; }} */
                  //@ ghost public static int i = 0;
                  //@ public invariant i == 0;
                  //@ ensures i == 0;
                  static public int m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                static public int m() {
                  //@ set i = AB.mm();
                  return 0;
                }
                public static void main(String[] args) {
                  m();
                  System.out.println("END");
                } }
                """
                ,"/tt/A.java:2: JML postcondition is false"  // TODO: Would like this to be line 4
                ,"/$A/tt/A.jml:5: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:7: JML postcondition is false"
                ,"/$A/tt/A.jml:5: Associated declaration: /tt/A.java:7:"
                ,"END"
                );
    }
    
    @Test public void testStaticInvariant() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ static public invariant i == 0;
                  public static void m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static public int i = 0;
                  static public void m() { i = 1-i; }
                  public static void main(String[] args) {
                    m();
                    System.out.println("MID " + i);
                    m();
                    System.out.println("END " + i);
                } }
                """
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()" // callee invariant by callee
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:5: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])" // callee invariant by caller
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:5:"
                ,"MID 1"
                ,"/tt/A.java:7: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())" // callee invariant by caller
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:7:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()" // callee invariant by callee
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"END 0"
                );
    }

    @Test public void testStaticInvariant2() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ static public invariant i == 0;
                  public void m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static public int i = 0;
                  public void m() { i = 1-i; }
                  public static void main(String[] args) {
                    new A().m();
                    System.out.println("MID");
                    new A().m(); i = 5;
                    System.out.println("MID");
                    new A().m();
                    System.out.println("END");
                } }
                """
                // i == 0 initially
                // i == 1 on exit from m
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"  // Leaving m
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:5: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:5:"
                ,"MID" // line 6
                // The implicit constructor A() is pure, so it does not check the static invariant (#1156)
                // i still 1, since it is static
                ,"/tt/A.java:7: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:7:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                // now i is 5
                ,"MID"
                
                ,"/tt/A.java:9: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:9:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:9: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:9:"
                ,"END"
                ,"/tt/A.java:4: JML invariant is false on leaving method tt.A.main(java.lang.String[])"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:4:"
                );
    }

    @Test public void testInvariant() { 
        addOptions("--rac-show-source=source");
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ public invariant i == 0;
                  public void m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  public int i = 0; static int j;
                  public void m() { i = 1-i; }
                  public static void main(String[] args) {
                    new A().m();
                    j = 0; System.out.println("MID"); j = 1;
                    new A().m();
                    j = 2; System.out.println("END");
                } }
                """
                
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()" // Leaving m(), Line 5
                ,"  public void m() { i = 1-i; }"
                ,"              ^"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"  //@ public invariant i == 0;"
                ,"             ^"
                ,"/tt/A.java:5: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"    new A().m();"
                ,"             ^"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:5:"
                ,"  //@ public invariant i == 0;"
                ,"             ^"
                ,"MID"
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"
                ,"  public void m() { i = 1-i; }"
                ,"              ^"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"  //@ public invariant i == 0;"
                ,"             ^"
                ,"/tt/A.java:7: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"    new A().m();"
                ,"             ^"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:7:"
                ,"  //@ public invariant i == 0;"
                ,"             ^"
                ,"END"
                );
    }

    @Test public void testInitially() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ public initially i == 1;
                  //@ public initially j == 1;
                  //@ public invariant i == j;
                  public void m();
                  /*@ assignable j; */
                  public A();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  public int i = 0;
                  static public int j = 0;
                  public A() { i++; j++; }
                  public void m() { i++; j++; }
                  public static void main(String[] args) {
                    System.out.println(\"START\");
                    new A().m();  // OK
                    System.out.println(\"MID\");
                    new A().m();
                    System.out.println(\"END\");
                  }
                }
                """
                ,"START"
                ,"MID"
                ,"/tt/A.java:4: verify: JML invariant is false on leaving method tt.A.A()"  // i == 1, j == 3, callee check
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: verify: JML initially clause is false at exit from constructor"  // j == 3, callee check
                ,"/$A/tt/A.jml:3: verify: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:10: verify: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])" // caller check
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:10:"
                ,"/tt/A.java:10: verify: JML initially clause is false at exit from constructor" // j == 3, caller check, assumption
                ,"/$A/tt/A.jml:3: verify: Associated declaration: /tt/A.java:10:"
                ,"/tt/A.java:10: verify: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:10:"
                ,"/tt/A.java:5: verify: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:5:"
                ,"/tt/A.java:5: verify: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:5:"
                ,"/tt/A.java:10: verify: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/A.jml:4: verify: Associated declaration: /tt/A.java:10:"
                ,"END"
                );
    }

    @Test public void testConstraint() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ constraint i == \\old(i)+1;
                  void m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  int i = 1;
                  void m() { i *= 2; }
                  public static void main(String[] args) {
                    A a = new A();
                    System.out.println("START");
                    a.m();
                    System.out.println("MID");
                    a.m();
                    System.out.println("END");
                } }
                """
                ,"START"
                ,"MID"
                ,"/tt/A.java:3: JML constraint clause is false on leaving method"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:9: JML constraint clause is false on leaving method"
                ,"/$A/tt/A.jml:2: Associated declaration: /tt/A.java:9:"
                ,"END"
                );
    }

    @Test public void testHelper() {
        addMockFile("$A/tt/A.jml",
                """
                package tt; public class A {
                  //@ invariant i == 0;
                  /*@ private helper */ void m();
                }
                """
                );
        helpRacText("tt.A",
                """
                package tt; public class A {
                  int i = 0;
                  private void m() { i = 1-i; }
                  public static void main(String[] args) {
                    new A().m(); System.out.println("MID"); new A().m(); System.out.println("END"); } }
                """
                ,"MID"
                ,"END"
                );
    }

    @Test public void testSuchThat() {
        addOptions("--rac-show-source=source");
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    static int j = 5; //@ in i;
                    //@ static model int i;
                    //@ static represents i \\such_that i == j+1;
                    public static void main(String[] args) {
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:4: warning: JML model field does not have a representation: i",26
                ,"/tt/A.java:5: Note: Not implemented for runtime assertion checking: relational represents clauses (\\such_that)",16 // FIXME -point to the \such_that token instead?
                ,"END"
                );
    }
   
    @Test public void testModelField() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                static int j = 5; //@ in i;
                //@ static model int i;
                //@ static represents i = j+1;
                public static void main(String[] args) {
                //@ set System.out.println("A " + i);
                 j = 10;
                //@ set System.out.println("A " + i);
                System.out.println("END"); }
                //@ static ghost int ii;
                }
                """
                ,"A 6"
                ,"A 11"
                ,"END"
                );
    }
   
    // FIXME - this results of this test are different when run standalone
    @Test public void testModelFieldST() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    static int j = 5; //@ in i;
                    //@ static model int i;
                    //@ static represents i \\such_that i==j+1;
                    //@ static represents i = j+1;
                    public static void main(String[] args) {
                        //@ set System.out.println("A " + i);
                        j = 10;
                        //@ set System.out.println("A " + i);
                        System.out.println("END");
                    }
                    //@ static ghost int ii;
                }
                """
                ,"/tt/A.java:5: Note: Not implemented for runtime assertion checking: relational represents clauses (\\such_that)",16
                ,"A 6"
                ,"A 11"
                ,"END"
                );
    }
   
    /** Duplicate represents */
    @Test public void testModelField1() {
        continueAnyway = true;
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    static int j = 5; //@ in i;
                    //@ static model int i;
                    //@ static represents i = j+1;
                    //@ static represents i = j;
                    public static void main(String[] args) {
                        //@ set System.out.println("A " + i);
                        j = 10;
                        //@ set System.out.println("A " + i);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:6: warning: Duplicate represents clause - only the first is used for RAC",16
                ,"A 6"
                ,"A 11"
                ,"END"
                );
    }
   
    // TODO - the following two tests fail when the compile policy is
    // SIMPLE instead of BY_TODO - for some reason the principal class
    // file (PA or QA) does not get written.
   
    /** Represents with super model field */
    @Test public void testModelField3() {
        continueAnyway = true; // That is, even though there are compile errors
        helpRacText("tt.PA",
                """
                package tt;
                public class PA extends PB {
                    int j = 5; //@ in i;
                    //@  represents i = j+1;
                    public static void main(String[] args) {
                        PA a = new PA();
                        PB b = new PB();
                        //@ set System.out.println("A " + a.i);
                        //@ set System.out.println("B " + b.i);
                        b = new PA();
                        //@ set System.out.println("B " + b.i);
                        System.out.println("END");
                    }
                }
                class PB {
                    //@ model  int i;
                }
                """
                ,"/tt/PA.java:16: warning: JML model field does not have a representation: i",20
                ,"A 6"
                ,"B 0"
                ,"B 6"
                ,"END"
                );
    }

    /** Represents with super model field */
    @Test public void testModelField3a() {
        helpRacText("tt.PA",
                """
                package tt;
                public class PA extends PB {
                    int j = 5; //@ in i;
                    //@  represents super.i = j+1;
                    public static void main(String[] args) {
                        PA a = new PA();
                        PB b = new PB();
                        //@ set System.out.println("A " + a.i);
                        //@ set System.out.println("B " + b.i);
                        b = new PA();
                        //@ set System.out.println("B " + b.i);
                        System.out.println("END");
                    }
                }
                class PB {
                    //@ model protected int i; represents i = 100;
                }
                """
                ,"A 6"
                ,"B 100"
                ,"B 6"
                ,"END"
                );
    }

    /** Represents with super model field */
    @Test public void testModelField3b() {
        helpRacText("tt.PA",
                """
                package tt;
                public class PA extends PB {
                    int j = 5; //@ in i;
                    //@  represents super.i = j+1;
                    public static void main(String[] args) {
                        PA a = new PA();
                        //@ set System.out.println("A " + a.i);
                        PB b = new PA();
                        //@ set System.out.println("B " + b.i);
                        System.out.println("END");
                    }
                }
                class PB {
                    //@ model protected int i;
                }
                """
                ,"/tt/PA.java:14: warning: JML model field does not have a representation: i",29
                ,"A 6"
                ,"B 6"
                ,"END"
                );
    }

    /** Using a model field in a field access */
    @Test public void testModelField1a() {
        helpRacText("tt.PA",
                """
                package tt;
                public class PA {
                    static int j = 5; //@ in i;
                    //@ model int i; represents i = j;
                    public static void main(String[] args) {
                        PA a = new PA();
                        //@ set System.out.println(\"A \" + a.i);
                        PB b = new PB();
                        //@ set System.out.println(\"B \" + b.i);
                        System.out.println(\"END\");
                    }
                }
                class PB {
                    //@ model int i; represents i = PA.j+1;
                }
                """
                ,"A 5"
                ,"B 6"
                ,"END"
                );
    }

    /** Represents with super model field */
    @Test public void testModelField4() {
        addOptions("--rac-missing-model-field-rep=zero");
        helpRacText("tt.QA",
                """
                package tt;
                public class QA extends QB {
                  int j = 5;
                  public static void main(String[] args) {
                    QA a = new QA();
                    QB b = new QB();
                    //@ set System.out.println(\"A \" + a.i);
                    //@ set System.out.println(\"B \" + b.i);
                    b = new QA();
                    //@ set System.out.println(\"B \" + b.i);
                    System.out.println(\"END\");
                  }
                }
                class QB { //@ model  int i;
                }
                """
                ,"/tt/QA.java:14: warning: JML substituting zero-equivalent representation because model field does not have a representation: i",27
                ,"A 0"
                ,"B 0"
                ,"B 0"
                ,"END"
                );
    }

    /** Model field with no represents */
    @Test public void testModelField2() {
        addOptions("--rac-missing-model-field-rep=skip");
        expectedExit = 0;
        continueAnyway = true;
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static int j = 5;
                  //@ static model int i;
                  public static void main(String[] args) {
                    //@ set System.out.println(\"A \" + i);
                    System.out.println(\"END\");
                  }
                }
                """
                ,"/tt/A.java:3: warning: JML model field does not have a representation: i", 24
                ,"/tt/A.java:5: warning: JML ignoring statement because model field does not have a representation: tt.A.i",39
                ,"END"
        );
    }

    /** Model field with no represents */
    @Test public void testModelField2x() {
        addOptions("--rac-missing-model-field-rep=zero");
        expectedExit = 0;
        continueAnyway = true;
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static int j = 5;
                  //@ static model int i;
                  public static void main(String[] args) {
                    //@ set System.out.println(\"A \" + i);
                    System.out.println(\"END\");
                  }
                }
                """
                ,"/tt/A.java:3: warning: JML substituting zero-equivalent representation because model field does not have a representation: i", 24
                ,"A 0"
                ,"END"
        );
    }
   
    /** Forall, exists quantifier */
    @Test public void testForallQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost boolean n = (\\forall int i; 0<=i && i<=5; i >= 2);
                        //@ ghost boolean nn = (\\exists int i; 0<=i && i<=5; i >= 2);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A false true"
                ,"END"
        );
    }

    /** Forall, exists quantifier */
    @Test public void testForallQuantifier2() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost boolean n = (\\forall int i; 0<=i && i<=5; i >= 0);
                        //@ ghost boolean nn = (\\exists int i; 0<=i && i<=5; i >= 6);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A true false"
                ,"END"
        );
    }

    /** Forall, exists quantifier */
    @Test public void testForallQuantifier3() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost boolean n = (\\forall int i; ; i >= 0);
                        //@ set System.out.println("A " + n);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:4: Note: Not implemented for runtime assertion checking: ghost declaration containing a quantified expression whose bounds cannot be determined",32
                ,"/tt/A.java:5: Note: Not implemented for runtime assertion checking: set statement containing ghost variable n, whose initializer is not implemented",43
                ,"END"
        );
    }

    /** Forall, exists quantifier */
    @Test public void testForallQuantifier5() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost boolean n = (\\exists int i; i == 4; i >= 3);
                        //@ ghost boolean nn = (\\exists int i; !(i < 0 || i > 5); i == 3);
                        //@ set nn &= (\\exists int i; 0 < i < 5; i == 3);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A true true"
                ,"END"
        );
    }

    @Test public void testForallQuantifier4() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost boolean n = (\\forall int i; 0<i && i<=5; (\\exists int j; 0<=j && j < 5; j<i));
                        //@ ghost boolean nn = (\\forall int i; 0<=i && i<=5; (\\exists int j; 0<=j && j < 5; j<i));
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A true false"
                ,"END"
        );
    }
    
    /** Numof quantifier */
    @Test public void testCountQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n1 = (\\num_of int i; 0 <= i && i <= 5; true);
                        //@ ghost long n2 = (\\num_of int i; 0 < i && i < 5; true);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 6 4"
                ,"END"
        );
    }

    /** Numof quantifier */
    @Test public void testCountQuantifier3() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n = (\\num_of int i; 0 <= i && i < 5; i >= 2);
                        //@ ghost long nn = (\\num_of int i; 0 <= i && i < 5; false);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 3 0"
                ,"END"
        );
    }

    /** Numof quantifier */
    @Test public void testCountQuantifierExt() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static int m = 2;
                    public static void main(String[] argv) {
                        //@ ghost long n = (\\num_of int i; 0 <= i && i < 5; i >= m);
                        //@ ghost long nn = (\\num_of int i; 0 <= i && i < 5; m > 0);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 3 5"
                ,"END"
        );
    }
    
    /** Possible implementation of the \num_of quantifier */
    @Test public void testCountQuantifierExtA() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                    public static int m = 2;
                    public static void main(String[] argv) {
                    /*@ ghost var v = new org.jmlspecs.runtime.Utils.ValueInt() {
                            public int value(final Object[] args) {
                                int count = 0;
                                int lo = (Integer)(args[0]);
                                int hi = (Integer)(args[1]);
                                int i = lo;
                                while (i <= hi) {
                                    if (i>=lo && i<=hi) count++; i++;
                                }
                                return count;
                            }
                        };
                        ghost int nnn = v.value(new Object[]{0,5});
                        set System.out.println(\"A \" + nnn );
                    @*/
                    System.out.println(\"END\");
                }}
                """
                ,"A 6"
                ,"END"
        );
    }
    
    /** Possible implementation of the \num_of quantifier */
    //  FIXME - crashes, despite its similarity to the test above
    @Test public void testCountQuantifierExtB() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                    public static int m = 2;
                    public static void main(String[] argv) {
                    /*@ ghost var nnn = new org.jmlspecs.runtime.Utils.ValueInt() {
                            public int value(final Object[] args) {
                                int count = 0;
                                int lo = (Integer)(args[0]);
                                int hi = (Integer)(args[1]);
                                int i = lo;
                                while (i <= hi) {
                                    if (i>=lo && i<=hi) count++;
                                    i++;
                                }
                                return count;
                            }
                        }.value(new Object[]{0,5});
                        set System.out.println(\"A \" + nnn );
                    @*/
                    System.out.println(\"END\");
                }}
                """
                ,"A 6"
                ,"END"
        );
    }
    
    /** Numof quantifier */
    @Test public void testCountQuantifierExtE() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static int m = 2;
                    //@ ensures (\\num_of int i; 0 <= i && i < 5; i >= m) == 3;
                    //@ ensures (\\num_of int i; 0 <= i && i < 5; i >= m) == 4;
                    public static void main(String[] argv) {
                        System.out.println("END");
                    }
                }
                """
                ,"END"
                ,"/tt/A.java:6: verify: JML postcondition is false"
                ,"/tt/A.java:5: verify: Associated declaration: /tt/A.java:6:"
        );
    }

    // FIXME - quantifiers witrh multiple declarations
    /** Numof quantifier */
    @Test public void testCountTwo() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n1 = (\\num_of int i,j; 0 <= i && i <= 5 && 0 <= j && j < i; true);
                        //@ set System.out.println("A " + n1);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:4: Note: Not implemented for runtime assertion checking: ghost declaration containing a quantified expression whose bounds cannot be determined",30
                ,"/tt/A.java:5: Note: Not implemented for runtime assertion checking: set statement containing ghost variable n1, whose initializer is not implemented",43
                ,"END"
        );
    }
    
    /** Sum quantifier */
    @Test public void testSumQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost int n = (\\sum int i; 0<i && i<=5; i+1);
                        //@ ghost int nn = (\\sum int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 20 0"
                ,"END"
        );
    }

    /** Sum quantifier */
    @Test public void testProdQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost int n = (\\product int i; 0<i && i<=5; i+1);
                        //@ ghost int nn = (\\product int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 720 1"
                ,"END"
        );
    }

    /** Max quantifier */
    @Test public void testMaxQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost int n = (\\max int i; 0<=i && i<=5 && (i%2)==0; i+1);
                        //@ ghost int nn = (\\max int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\max expression" // the empty range
                ,"A 5 -2147483648"
                ,"END"
        );
    }

    /** Max quantifier, with function call */
    @Test public void testMaxQuantifier2() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static int inc(int i) { return i + 10; }
                    public static void main(String[] argv) {
                        //@ ghost int n = (\\max int i; 0<=i && i<=5 && (i%2)==0; inc(i));
                        //@ ghost int nn = (\\max int i; -9<=i && i<=5; Math.abs(i));
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 14 9"
                ,"END"
        );
    }

    /**  quantifier over short */
    @Test public void testShortQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost short n1 = (\\max int i; 0<=i && i<=5; (short)(i+10));
                        //@ ghost short n2 = (\\min int i; 0<=i && i<=5; (short)(i+10));
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 15 10"
                ,"END"
        );
    }

    /**  quantifier over short */
    @Test public void testShortQuantifierB() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost short n1 = (\\max short i; 2<=i && i<=5; i);
                        //@ ghost short n2 = (\\min short i; 2<=i && i<=5; i);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 5 2"
                ,"END"
        );
    }

    /**  quantifier over byte */
    @Test public void testByteQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost byte n1 = (\\max int i; 2<=i && i<=5; (byte)i);
                        //@ ghost byte n2 = (\\min int i; 2<=i && i<=5; (byte)i);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 5 2"
                ,"END"
        );
    }

    /**  quantifier over byte */
    @Test public void testByteQuantifierB() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost byte n1 = (\\max byte i; 2<=i && i<=5; i);
                        //@ ghost byte n2 = (\\min byte i; 2<=i && i<=5; i);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 5 2"
                ,"END"
        );
    }

    /**  quantifier over long */
    @Test public void testLongQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n1 = (\\max int i; 0<=i && i<=5; (i+10L));
                        //@ ghost long n2 = (\\min int i; 0<=i && i<=5; (i+10L));
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 15 10"
                ,"END"
        );
    }

    /**  quantifier over long */
    @Test public void testLongQuantifierB() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n1 = (\\max long i; 0<=i && i<=5; (i+10L));
                        //@ ghost long n2 = (\\min long i; 0<=i && i<=5; (i+10L));
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 15 10"
                ,"END"
        );
    }

    /**  quantifier over double */
    @Test public void testDoubleQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost double n1 = (\\max int i; 0<=i && i<=5; (double)(i+10.5));
                        //@ ghost double n2 = (\\min int i; 0<=i && i<=5; (double)(i+10.5));
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 15.5 10.5"
                ,"END"
        );
    }

    /**  quantifier over float */
    @Test public void testFloatQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost float n1 = (\\max int i; 0<=i && i<=5; (float)(i+10.5));
                        //@ ghost float n2 = (\\min int i; 0<=i && i<=5; (float)(i+10.5));
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A 15.5 10.5"
                ,"END"
        );
    }

    /**  quantifier over char */
    @Test public void testCharQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost char n1 = (\\max int i; 'a'<i && i<='q'; (char)i);
                        //@ ghost char n2 = (\\min int i; 'a'<i && i<='q'; (char)i);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A q b"
                ,"END"
        );
    }

    /**  quantifier over char */
    @Test public void testCharQuantifierB() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost char n1 = (\\max char i; 'a'<i && i<='q'; i);
                        //@ ghost char n2 = (\\min char i; 'a'<i && i<='q'; i);
                        //@ set System.out.println("A " + n1 + " " + n2);
                        System.out.println("END");
                    }
                }
                """
                ,"A q b"
                ,"END"
        );
    }

    /** Min quantifier */
    @Test public void testMinQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost int n = (\\min int i; 0<=i && i<=5 && (i%2)==1; i+1);
                        //@ ghost int nn = (\\min int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\min expression" // the empty range
                ,"A 2 2147483647"
                ,"END"
        );
    }

    /** Max quantifier */
    @Test public void testMaxLongQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n = (\\max int i; 0<=i && i<=5 && (i%2)==0; (long)i+1);
                        //@ ghost long nn = (\\max int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\max expression" // the empty range
                ,"A 5 -2147483648"
                ,"END"
        );
    }

    /** Min quantifier */
    @Test public void testMinLongQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost long n = (\\min int i; 0<=i && i<=5 && (i%2)==1; (long)i+1);
                        //@ ghost long nn = (\\min int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\min expression" // the empty range
                ,"A 2 2147483647"
                ,"END"
        );
    }

    /** Max quantifier */
    @Test public void testMaxDoubleQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost double n = (\\max int i; 0<=i && i<=5 && (i%2)==0; (double)i+1);
                        //@ ghost double nn = (\\max int i; 0<i && i<0; i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\max expression" // the empty range
                ,"A 5.0 -2.147483648E9"
                ,"END"
        );
    }

    /** double quantifier */
    @Test public void testMinDoubleQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] argv) {
                        //@ ghost double n = (\\min int i; 0<=i && i<=5 && (i%2)==1; (double)i+1);
                        //@ ghost double nn = (\\min int i; 0<i && i<0; (double)i+1);
                        //@ set System.out.println("A " + n + " " + nn);
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML there is no value satisfying the range of the \\min expression" // the empty range
                ,"A 2.0 1.7976931348623157E308"
                ,"END"
        );
    }
    
    /** boolean quantifier */
    @Test public void testBooleanQuantifier() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                  public static void main(String[] argv) {
                    boolean bb = true;
                    //@ ghost int n = (\\sum boolean i; bb; (i?2:5));
                    //@ ghost int nn = (\\sum boolean i; !i; (i?2:5));
                    //@ ghost int nnn = (\\sum boolean i; i; (i?2:5));
                    //@ ghost int nnnn = (\\sum boolean i; false; (i?2:5));
                    //@ set System.out.println("A " + n + " " + nn + " " + nnn + " " + nnnn);
                    System.out.println(\"END\");
                  }
                }
                """
                ,"A 7 5 2 0"
                ,"END"
        );
    }
    
    /** Object quantifier */
    @Test public void testObjectQuantifier() {
        helpRacText("tt.A",
                """
                package tt;
                import java.util.*;
                public class A {
                    public static void main(String[] argv) {
                        List<Object> list = new LinkedList<Object>();
                        //@ ghost long n = (\\num_of Object o; list.contains(o); true);
                        Object oo = new Object(); list.add(new Object());
                        //@ ghost long nn = (\\num_of Object o; list.contains(o) && true; true);
                        list.add(oo);
                        //@ ghost long nnn = (\\num_of Object o; list.contains(o) && o == oo; true);
                        //@ set System.out.println("A " + n + " " + nn + " " + nnn);
                        System.out.println("END");
                    }
                }
                """
                ,"A 0 1 1"
                ,"END"
        );
    }
    
    /** Represents with super model field */
    @Test public void testModelField5a() {
        continueAnyway = true;
        addMockFile("$A/tt/B.java","package tt; class B{ //@ model int i; \n}");
        helpRacText("tt.A",
                """
                package tt;
                public class A extends tt.B {
                    int j = 5;
                    public static void main(String[] args) {
                        A a = new A();
                        tt.B b = new tt.B();
                        // @ debug System.out.println("A " + a.i);
                        // @ debug System.out.println("B " + b.i);
                        b = new A();
                        // @ debug System.out.println("B " + b.i);
                        System.out.println("END");
                    }
                }
                """
                ,"/$A/tt/B.java:1: warning: JML model field does not have a representation: i",36
                ,"END"
                );
    }

    /** Represents with super model field */
    @Test public void testModelField5() {
        addOptions("--rac-missing-model-field-rep=zero");
        continueAnyway = true;
        addMockFile("$A/tt/B.java","package tt; class B{ //@ model int i; \n}");
        helpRacText("tt.A",
                """
                package tt;
                public class A extends tt.B {
                    int j = 5;
                    public static void main(String[] args) {
                        A a = new A();
                        tt.B b = new tt.B();
                        //@ set System.out.println("A " + a.i);
                        //@ set System.out.println("B " + b.i);
                        b = new A();
                        //@ set System.out.println("B " + b.i);
                        System.out.println("END");
                    }
                }
                """
                ,"/$A/tt/B.java:1: warning: JML substituting zero-equivalent representation because model field does not have a representation: i",36
                ,"A 0"  //FIXME - check this
                ,"B 0"
                ,"B 0"
                ,"END"
                );
    }

    @Test public void testNullAssignment() {
        helpRacText("tt.A",
                """
                package tt;
                import org.jmlspecs.annotation.*;
                @NullableByDefault
                public class A {
                    /*@non_null*/ static String o="",oo=""; static Object ooo;
                    public static void main(String[] args) {
                        oo = null;
                        ooo = null;
                        /*@ non_null*/ String local = "";
                        local = (String)ooo;
                        System.out.println("END");
                    }
                }
                class B { //@ model int i; represents i = 0;
                }
                """
                ,"/tt/A.java:7: JML assignment of null to a non_null variable"
                ,"/tt/A.java:10: JML assignment of null to a non_null variable"
                ,"END"
                ,"/tt/A.java:5: JML non-null field is null"
                );
    }

    @Test public void testNullAssignment2() {
        helpRacText("tt.A",
                """
                package tt;
                import org.jmlspecs.annotation.*;
                @NullableByDefault
                public class A {
                    /*@non_null*/ static Object o,oo; static Object ooo;
                    public static void main(String[] args) {
                        A.oo = null;
                        A.ooo = null;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:5: JML static initialization may be incorrect: non-null static field has null value: o"
                ,"/tt/A.java:5: JML static initialization may be incorrect: non-null static field has null value: oo"
                ,"/tt/A.java:7: JML assignment of null to a non_null variable"
                ,"END"
                ,"/tt/A.java:5: JML non-null field is null"
                ,"/tt/A.java:5: JML non-null field is null"
                );
    }
    
    // FIXME - no warning when exception is allowed?
    @Test public void testNullReference() {
        expectedRACExit = 1;
        helpRacText("tt.A",
                """
                package tt; import org.jmlspecs.annotation.*; public class A  {
                  /*@ nullable*/ static A a = null;
                  /*@ nullable*/ A b = null;
                  static int i = 9;
                  public static void main(String[] args) {
                    int j; j = A.i;
                    j = a.i; // No null dereference warning since i is static
                    try { j = a.b.i; } catch (NullPointerException e) { System.out.println(e); } //@ forbid NullPointerException;// Exception
                    //@ ghost int k; set k = A.i;
                    //@ set k = a.i;
                    //@ set k = a.b.i; // ERROR
                    System.out.println("END");
                  }
                }
                """
                ,"/tt/A.java:8: verify: JML A null object is dereferenced"
                ,"java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"/tt/A.java:11: verify: JML A null object is dereferenced within a JML expression"
                ,"/tt/A.java:11: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"Exception in thread \"main\" org.jmlspecs.runtime.JmlAssertionError: /tt/A.java:11: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"\tat java.base/org.jmlspecs.runtime.Utils.createException"+locA
                ,"\tat java.base/org.jmlspecs.runtime.Utils.evaluationError"+locE
                ,"\tat tt.A.main(A.java:11)"
                ,"Caused by: java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"\t... 1 more"
                );
    }

    @Test public void testNullReference2() {
        expectedRACExit = 1;
        helpRacText("tt.A",
                """
                package tt; import org.jmlspecs.annotation.*; public class A  {
                  /*@ nullable*/ static A a = null;
                  /*@ nullable*/ A b = null;
                  static int i = 9;
                  public static void main(String[] args) {
                    int j; j = A.i;
                    j = a.i; // No null dereference warning since i is static
                    try { j = a.b.i; } catch (NullPointerException e) { System.out.println(e); } // Exception
                    //@ ghost int k; set k = A.i;
                    //@ set k = a.i;
                    //@ set k = a.b.i; // ERROR
                    System.out.println("END");
                  }
                }
                """
                ,"java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"/tt/A.java:11: verify: JML A null object is dereferenced within a JML expression"
                ,"/tt/A.java:11: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"Exception in thread \"main\" org.jmlspecs.runtime.JmlAssertionError: /tt/A.java:11: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"\tat java.base/org.jmlspecs.runtime.Utils.createException"+locA
                ,"\tat java.base/org.jmlspecs.runtime.Utils.evaluationError"+locE
                ,"\tat tt.A.main(A.java:11)"
                ,"Caused by: java.lang.NullPointerException: Cannot read field \"b\" because \"tt.A.a\" is null"
                ,"\t... 1 more"
                );
    }

    @Test public void testNullInitialization() {
        helpRacText("tt.A",
                """
                package tt;
                /*@nullable_by_default*/
                public class A {
                    /*@non_null*/ static Object o,oo = null;
                    static String ooo = null;
                    //@ non_null ghost static Object oooo = null;
                    public static void main(String[] args) {
                        /*@ non_null*/ String local = ooo;
                        //@ ghost non_null String loc = null;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:4: JML null initialization of non_null variable oo"
                ,"/tt/A.java:6: JML null initialization of non_null variable oooo"
                ,"/tt/A.java:4: JML static initialization may be incorrect: non-null static field has null value: o"
                ,"/tt/A.java:4: JML static initialization may be incorrect: non-null static field has null value: oo"
                ,"/tt/A.java:6: JML static initialization may be incorrect: non-null static field has null value: oooo"
                ,"/tt/A.java:8: JML null initialization of non_null variable local"
                ,"/tt/A.java:9: JML null initialization of non_null variable loc"
                ,"END"
                ,"/tt/A.java:4: JML non-null field is null" // FIXME - add the name of the field
                ,"/tt/A.java:4: JML non-null field is null"
                ,"/tt/A.java:6: JML non-null field is null"
                );
    }
    
    @Test public void testNullDefault() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    /*@nullable*/ static Object o,oo = null;
                    static Object ooo = null;
                    //@ nullable ghost static Object oooo = null;
                    public static void main(String[] args) {
                        /*@ nullable*/ String local = (String)ooo;
                        //@ ghost String loc = null;
                        System.out.println("END");
                    }
                }
                class B {
                }
                """
                ,"/tt/A.java:4: JML null initialization of non_null variable ooo"
                ,"/tt/A.java:4: JML static initialization may be incorrect: non-null static field has null value: ooo"
                ,"/tt/A.java:7: JML non-null field is null"
                ,"/tt/A.java:8: JML null initialization of non_null variable loc"
                ,"END"
                ,"/tt/A.java:4: JML non-null field is null"
                );
    }
    
    @Test public void testNullInit() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    /*@nullable*/ public static Object o,oo = null;
                    public static Object ooo = null;
                    //@ public static invariant o != ooo;
                    //@ nullable ghost static Object oooo = null;
                    public static void main(String[] args) {
                        /*@ nullable*/ String local = (String)ooo;
                        //@ ghost String loc = null;
                        System.out.println("END");
                    }
                }
                """
                ,"/tt/A.java:4: JML null initialization of non_null variable ooo"
                ,"/tt/A.java:4: JML static initialization may be incorrect: non-null static field has null value: ooo"
                ,"/tt/A.java:2: JML static invariant is false"
                ,"/tt/A.java:5: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:7: JML assumed invariant is false on entering method tt.A.main(java.lang.String[])"
                ,"/tt/A.java:5: Associated declaration: /tt/A.java:7:"
                ,"/tt/A.java:8: JML non-null field is null"
                ,"/tt/A.java:9: JML null initialization of non_null variable loc"
                ,"END"
                ,"/tt/A.java:7: JML invariant is false on leaving method tt.A.main(java.lang.String[])"
                ,"/tt/A.java:5: Associated declaration: /tt/A.java:7:"
                ,"/tt/A.java:4: JML non-null field is null"
                );
    }
    
    // FIXME
    // check readable, writable, monitors for
    // check modifiers?
    // check more method clauses
    // check other expression types
    // what about assignable
    // check any problems with grouped clauses
    @Test public void testNotImplemented() {
        expectedExit = 1;
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    //@ axiom true;
                    //@ public invariant \\duration(true) == 0;
                    //@ public model long i;
                    //@ public represents i =  \\duration(true);
                    //@ public constraint \\duration(true) == 0;
                    //@ public initially \\duration(true) == 0;
                    public static void main(String[] args) {
                        \s
                        //@ assert \\duration(true) == 0;
                        //@ assume \\duration(true) == 0;
                        //@ ghost long k = \\duration(true);
                        //@ set k = \\duration(true);
                        //@ set k = \\duration(true);
                        System.out.println("END");
                    }
                    //@ ghost long z = \\duration(true);
                    //@ ghost long[] zz = { \\duration(true) } ;
                    /*@ requires \\duration(true) == 0;*/
                    int ma() { return 0; }
                    //@ ensures \\duration(true) == 0;
                    //@ signals (Exception ex) \\duration(true) == 0;
                    //@ signals_only RuntimeException;
                    //@ diverges \\duration(true) == 0;
                    //@ duration  \\duration(true);
                    //@ working_space \\duration(true);
                    int mb() { return 0; }
                }
                """    // FIXME - the column positions are unexpected
                ,"/tt/A.java:11: Note: Not implemented for runtime assertion checking: assert statement containing \\duration",29
                ,"/tt/A.java:12: Note: Not implemented for runtime assertion checking: assume statement containing \\duration",29
                ,"/tt/A.java:13: Note: Not implemented for runtime assertion checking: ghost declaration containing \\duration",37
                ,"/tt/A.java:14: Note: Not implemented for runtime assertion checking: set statement containing ghost variable k, whose initializer is not implemented",17
                ,"/tt/A.java:15: Note: Not implemented for runtime assertion checking: set statement containing ghost variable k, whose initializer is not implemented",17   // FIXME - should say debug not set
                ,"/tt/A.java:18: Note: Not implemented for runtime assertion checking: ghost declaration containing \\duration",33
                ,"/tt/A.java:19: Note: Not implemented for runtime assertion checking: ghost declaration containing \\duration",38
                ,"/tt/A.java:20: Note: Not implemented for runtime assertion checking: requires clause containing \\duration",27
                ,"/tt/A.java:7: Note: Not implemented for runtime assertion checking: constraint clause containing \\duration",36
                ,"/tt/A.java:22: Note: Not implemented for runtime assertion checking: ensures clause containing \\duration",26
                ,"/tt/A.java:23: Note: Not implemented for runtime assertion checking: signals clause containing \\duration",41
                ,"/tt/A.java:26: Note: Not implemented for runtime assertion checking: duration clause containing \\duration",28
                ,"/tt/A.java:27: Note: Not implemented for runtime assertion checking: working_space clause containing \\duration",32
                ,"/tt/A.java:4: Note: Not implemented for runtime assertion checking: invariant clause containing \\duration",35
                ,"/tt/A.java:8: Note: Not implemented for runtime assertion checking: initially clause containing \\duration",35
                ,"/tt/A.java:6: Note: Not implemented for runtime assertion checking: represents clause containing \\duration",41
                ,"/tt/A.java:6: error: Unrecoverable situation: Unimplemented construct in a method or model method or invariant or represents clause",41   // FIXME
                ,"END"
                );
    }
    
    @Test public void testNotImplemented2() {
        helpRacText("tt.A",
                """
                package tt;
                public class A {
                    public static void main(String[] args) {
                        m();
                        System.out.println("END");
                    }
                    //@   requires \\duration(true) == 0;
                    //@   ensures true;
                    //@ also
                    //@   requires \\duration(true) == 0;
                    //@   signals (Exception ex) true;
                    //@ also
                    //@   requires \\duration(true) == 0;
                    //@   signals_only RuntimeException;
                    //@ also
                    //@   ensures true;
                    static int m() { return 0; }
                }
                """
                ,"/tt/A.java:7: Note: Not implemented for runtime assertion checking: requires clause containing \\duration",29
                ,"/tt/A.java:10: Note: Not implemented for runtime assertion checking: requires clause containing \\duration",29
                ,"/tt/A.java:13: Note: Not implemented for runtime assertion checking: requires clause containing \\duration",29
                ,"END"
                );
    }

    // Testing inheritance of invariants; here m() is implemented for classes A and C, but not B
    @Test public void testSuperInvariant() {
        //addOptions("--rac-check-assumptions=false");
        helpRacText("tt.A",
                """
                package tt; public class A  extends B {
                 public void m() {} //@ public  invariant i == 1;
                public static void main(String[] args) {
                   new A().m();
                System.out.println("MID");
                   new B().m();
                System.out.println("MID");
                   new C().m();
                System.out.println("END");
                }}
                class B extends C { //@ public invariant i == 2;
                }
                class C {
                  Object o = this;
                  public int i=0;
                  public void m() {}
                  //@ public invariant i == 3;
                }
                """
                ,"/tt/A.java:13: JML invariant is false on leaving method tt.C.C()"  // Invariant in C, exiting C()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:13:"
                ,"/tt/A.java:11: JML invariant is false on leaving method tt.B.B()" // Invariant in C, exiting B()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:11: JML invariant is false on leaving method tt.B.B()" // Invariant in B, exiting B()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()" // Invariant in C, exiting A()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()" // Invariant in B, exiting A()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()" // Invariant in A, exiting A()
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])" // Invariant in C, exiting caller
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])" // Invariant in B, exiting caller
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])" // Invariant in A, exiting caller
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())" // Invariant in C, entering m
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())" // Invariant in B, entering m
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())" // Invariant in A, entering m
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()" // Invariant in C, beginning m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()" // Invariant in B, beginning m()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()" // Invariant in A, beginning m()
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()" // Invariant in C, completing m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()" // Invariant in B, completing m()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()" // Invariant in A, completing m()
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])" // Invariant in C, leaving m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])" // Invariant in B, leaving m()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])" // Invariant in A, leaving m()
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                ,"MID"
                ,"/tt/A.java:13: JML invariant is false on leaving method tt.C.C()"  // Invariant in C, exiting C()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:13:"
                ,"/tt/A.java:11: JML invariant is false on leaving method tt.B.B()" // Invariant in C, exiting B()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:11: JML invariant is false on leaving method tt.B.B()" // Invariant in B, exiting B()
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.B.B(), returning to tt.A.main(java.lang.String[])"
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.B.B(), returning to tt.A.main(java.lang.String[])"
                ,"/tt/A.java:11: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())" // Invariant in C, entering m() - this is C.m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:6:"
                // FIXME should be checking B's invariants as well, since the receiver is B, above
                ,"/tt/A.java:16: JML assumed invariant is false on entering method tt.C.m()" // Invariant in C, beginning m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:16:"
                ,"/tt/A.java:16: JML invariant is false on leaving method tt.C.m()" // Invariant in C, completing m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:16:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])" // Invariant in C, exiting m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:6:"
                ,"MID"
                ,"/tt/A.java:13: JML invariant is false on leaving method tt.C.C()"  // Invariant in C, exiting C()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:13:"
                ,"/tt/A.java:8: JML assumed invariant is false on leaving method tt.C.C(), returning to tt.A.main(java.lang.String[])"  // Invariant in C, exiting C()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:8:"
                ,"/tt/A.java:8: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())" // Invariant in C, entering m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:8:"
                ,"/tt/A.java:16: JML assumed invariant is false on entering method tt.C.m()" // Invariant in C, entering m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:16:"
                ,"/tt/A.java:16: JML invariant is false on leaving method tt.C.m()" // Invariant in C, leaving m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:16:"
                ,"/tt/A.java:8: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])" // Assumed Invariant in C, leaving m()
                ,"/tt/A.java:17: Associated declaration: /tt/A.java:8:"
                ,"END"
                );
    }

    // Like above, but with separate files
    @Test public void testSuperInvariantB() {
        addMockFile("$A/tt/B.java",
                """
                package tt; public class B extends tt.C {
                  //@ public invariant i == 2;
                }
                """);
        addMockFile("$A/tt/C.java",
                """
                package tt; public class C {
                  public int i=0; public void m() {}
                  //@ public invariant i == 3;
                }
                """);
        helpRacText("tt.A",
                """
                package tt; public class A  extends B {
                 public void m() {} //@public  invariant i == 1;
                public static void main(String[] args) {
                   new A().m();
                System.out.println("MID");
                   new B().m();
                System.out.println("MID");
                   new C().m();
                System.out.println("END");
                }}
                """
                ,"/$A/tt/C.java:1: JML invariant is false on leaving method tt.C.C()"  // leaving C() in A(), invariant in C
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:1:"
                ,"/$A/tt/B.java:1: JML invariant is false on leaving method tt.B.B()"  
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/B.java:1:"
                ,"/$A/tt/B.java:1: JML invariant is false on leaving method tt.B.B()"
                ,"/$A/tt/B.java:2: Associated declaration: /$A/tt/B.java:1:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML invariant is false on leaving method tt.A.A()"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.A(), returning to tt.A.main(java.lang.String[])"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML assumed invariant is false on entering method tt.A.m()"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:2:"

                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:2:"
                ,"/tt/A.java:2: JML invariant is false on leaving method tt.A.m()"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:2:"

                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                ,"MID"
                ,"/$A/tt/C.java:1: JML invariant is false on leaving method tt.C.C()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:1:"
                ,"/$A/tt/B.java:1: JML invariant is false on leaving method tt.B.B()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/B.java:1:"
                ,"/$A/tt/B.java:1: JML invariant is false on leaving method tt.B.B()"
                ,"/$A/tt/B.java:2: Associated declaration: /$A/tt/B.java:1:"

                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.B.B(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.B.B(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:6:"

                ,"/tt/A.java:6: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                // FIXME should be checking B's invariants as well, since the receiver is B, above
                
                ,"/$A/tt/C.java:2: JML assumed invariant is false on entering method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/$A/tt/C.java:2: JML invariant is false on leaving method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"MID"
                ,"/$A/tt/C.java:1: JML invariant is false on leaving method tt.C.C()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:1:"
                ,"/tt/A.java:8: JML assumed invariant is false on leaving method tt.C.C(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:8:"
                
                ,"/tt/A.java:8: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:8:"
                ,"/$A/tt/C.java:2: JML assumed invariant is false on entering method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/$A/tt/C.java:2: JML invariant is false on leaving method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/tt/A.java:8: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:8:"
                ,"END"
                );
    }

    @Test public void testStaticInhInvariant() {
        addMockFile("$A/tt/B.java",
                """
                package tt; public class B extends tt.C {
                  //@ static public invariant i == 2;
                }
                """);
        addMockFile("$A/tt/C.java",
                """
                package tt; public class C {
                  static public int i=0; static public void m() {}
                  //@ static public invariant i == 3;
                }
                """);
        helpRacText("tt.A",
                """
                package tt; public class A  extends tt.B {
                 //@ static public invariant i == 1;
                 static public void m() {}
                public static void main(String[] args) {
                System.out.println("A");
                   A.m();
                System.out.println("B");
                   tt.B.m();
                System.out.println("C");
                   tt.C.m();
                System.out.println("END");
                }}
                """
                ,"/$A/tt/C.java:1: JML static invariant is false"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:1:"
                ,"/$A/tt/B.java:1: JML static invariant is false"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/B.java:1:"
                ,"/$A/tt/B.java:1: JML static invariant is false"
                ,"/$A/tt/B.java:2: Associated declaration: /$A/tt/B.java:1:"
                ,"/tt/A.java:1: JML static invariant is false"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML static invariant is false"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:1: JML static invariant is false"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:1:"
                ,"/tt/A.java:4: JML assumed invariant is false on entering method tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on entering method tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML assumed invariant is false on entering method tt.A.main(java.lang.String[])"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                ,"A" // line 18
                ,"/tt/A.java:6: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.A.m())"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML assumed invariant is false on entering method tt.A.m()"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML invariant is false on leaving method tt.A.m()"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML assumed invariant is false on leaving method tt.A.m(), returning to tt.A.main(java.lang.String[])"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:6:"
                ,"B" // line 55
                ,"/tt/A.java:8: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:8:"
                ,"/$A/tt/C.java:2: JML assumed invariant is false on entering method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/$A/tt/C.java:2: JML invariant is false on leaving method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/tt/A.java:8: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:8:"
                ,"C" // line 68
                ,"/tt/A.java:10: JML invariant is false on entering method (Caller: tt.A.main(java.lang.String[]), Callee: tt.C.m())"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:10:"
                ,"/$A/tt/C.java:2: JML assumed invariant is false on entering method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/$A/tt/C.java:2: JML invariant is false on leaving method tt.C.m()"
                ,"/$A/tt/C.java:3: Associated declaration: /$A/tt/C.java:2:"
                ,"/tt/A.java:10: JML assumed invariant is false on leaving method tt.C.m(), returning to tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:10:"
                ,"END"
                ,"/tt/A.java:4: JML invariant is false on leaving method tt.A.main(java.lang.String[])"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on leaving method tt.A.main(java.lang.String[])"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:4: JML invariant is false on leaving method tt.A.main(java.lang.String[])"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:4:"
                );
    }
    
    // FIXME - many outputs need column numbers

    @Test public void testInheritedMethod() {
        addMockFile("$A/tt/B.java",
                """
                package tt; public class B extends tt.C implements I {
                  //@ also ensures i == 2;
                  public void m() {} ;
                }
                """);
        addMockFile("$A/tt/C.java",
                """
                package tt; public class C implements I {
                static public int i=0; \s
                //@ also ensures i == 3;
                 public void m() {} ;
                }
                """);
        addMockFile("$A/tt/I.java",
                """
                package tt; public interface I {
                  //@ ensures false;
                  public void m();
                }
                """);
        helpRacText("tt.A",
                """
                package tt; public class A  extends tt.B {
                //@ also ensures i == 2;
                public void m() {} ;
                public static void main(String[] args) {
                System.out.println("A");
                   (new A()).m();
                System.out.println("END");
                }}
                """
                ,"A"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/tt/I.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/tt/I.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/tt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/tt/B.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:6:"
                ,"END"
                );
    }
    
    @Test public void testInheritedMethod2() {
        addMockFile("$A/tt/B.java",
                """
                package tt; public class B extends ttt.C implements I {
                  //@ also private behavior
                  //@   ensures i == 2;
                  public void m() {} ;
                }
                """);
        addMockFile("$A/ttt/C.java",
                """
                package ttt; public class C implements tt.I {
                static public int i=0;
                //@ also ensures i == 3;
                 public void m() {} ;
                }
                """);
        addMockFile("$A/tt/I.java",
                """
                package tt; public interface I {
                  //@ ensures false;
                  public void m();
                }
                """);
        helpRacText("tt.A",
                """
                package tt; public class A  extends tt.B {
                //@ also ensures i == 2;
                public void m() {} ;
                public static void main(String[] args) {
                System.out.println("A");
                   (new A()).m();
                System.out.println("END");
                }}
                """
                ,"A"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/tt/I.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/$A/ttt/C.java:3: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:3: JML postcondition is false"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:3:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/tt/I.java:2: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/ttt/C.java:3: Associated declaration: /tt/A.java:6:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/tt/A.java:2: Associated declaration: /tt/A.java:6:"
                ,"END"
                );
    }
    
    @Test public void testInheritedMethod3() {
        addMockFile("$A/tt/C.java",
                """
                package tt; public class C {
                static public int i=0;
                //@ requires kc == 3;
                //@ ensures i == 3;
                 public void m(int kc) {} ;
                }
                """);
        addMockFile("$A/tt/B.java",
                """
                package tt; public class B extends C {
                  //@ also requires kb == 2;
                  //@ ensures i == 2;
                  public void m(int kb) {} ;
                }
                """);
        helpRacText("tt.A",
                """
                package tt; public class A  extends tt.B {
                //@ also requires ka==1;
                //@ ensures i == 1;
                public void m(int ka) {} ;
                public static void main(String[] args) {
                   System.out.println("C"); (new A()).m(3);
                   System.out.println("B"); (new A()).m(2);
                   System.out.println("A"); (new A()).m(1);
                   System.out.println("NONE"); (new A()).m(0);
                System.out.println("END");
                }}
                """
                ,"C"
                ,"/tt/A.java:4: JML postcondition is false"
                ,"/$A/tt/C.java:4: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:6: JML postcondition is false"
                ,"/$A/tt/C.java:4: Associated declaration: /tt/A.java:6:"
                ,"B"
                ,"/tt/A.java:4: JML postcondition is false"
                ,"/$A/tt/B.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:7: JML postcondition is false"
                ,"/$A/tt/B.java:3: Associated declaration: /tt/A.java:7:"
                ,"A"
                ,"/tt/A.java:4: JML postcondition is false"
                ,"/tt/A.java:3: Associated declaration: /tt/A.java:4:"
                ,"/tt/A.java:8: JML postcondition is false"
                ,"/tt/A.java:3: Associated declaration: /tt/A.java:8:"
                ,"NONE"
                ,"/tt/A.java:9: JML precondition is false"
                ,"/tt/A.java:4: Associated declaration: /tt/A.java:9:"
                ,"/tt/A.java:2: JML precondition is false"
                ,"END"
                );
    }
    
    @Test public void testAssignable() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static public int j=0,k;
                  //@ requires i > 0;
                  //@ modifies j;
                  //@ ensures j == i;
                  public static void setj(int i) {
                    j = i;
                  }
                  //@ ensures j == 1;
                  public static void main(String[] args) {
                    setj(0);
                  }
                }
                """
                ,"/tt/A.java:11: JML precondition is false"
                ,"/tt/A.java:6: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:3: JML precondition is false"
                ,"/tt/A.java:10: JML postcondition is false"
                ,"/tt/A.java:9: Associated declaration: /tt/A.java:10:"
        );
    }

    @Test public void testAssignable2() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static public int j=0,k;
                  //@ requires i > 0;
                  //@ modifies j;
                  //@ ensures j == i;
                  public static void setj(int i) {
                    k = i; // Intentionally k - but precondition is false, so does not violate the assignable clause
                  }
                  //@ ensures j == 1;
                  public static void main(String[] args) {
                    setj(0);
                  }
                }
                """
                ,"/tt/A.java:11: JML precondition is false"
                ,"/tt/A.java:6: Associated declaration: /tt/A.java:11:"
                ,"/tt/A.java:3: JML precondition is false"
                ,"/tt/A.java:10: JML postcondition is false"
                ,"/tt/A.java:9: Associated declaration: /tt/A.java:10:"
        );
    }

    @Ignore    // FIXME - assignable turned off for RAC, until we can decide fresh allocations
    @Test public void testAssignable3() {
        helpRacText("tt.A",
                """
                package tt; public class A {
                  static public int j=0,k;
                  //@ requires i > 0;
                  //@ modifies k;
                  //@ ensures j == i;
                  public static void setj(int i) {
                    j = i;
                  }
                  //@ ensures j == 1;
                  public static void main(String[] args) {
                    setj(1);
                  }
                }
                """
                ,"/tt/A.java:7: JML An item is assigned that is not in the assignable statement: .tt.A.j"
                ,"/tt/A.java:4: Associated declaration: /tt/A.java:7:" // FIXME - this does not make sense
        );
    }
    
    @Test public void testLabelledStatement() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { new A().m(); }
                 public void m() { int i=5;
                 outer: while (i > 0)  { --i; }
                 /*@ assert i == 0; */
                 System.out.println("END"); }}
                """
                ,"END");
    }

    @Test public void testLabelledStatement2() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { new A().m(); }
                 public void m() { int i=5;
                 outer: while (i > 0)  { --i; }
                 /*@ assert i == -1; */ }}
                """
                ,"/tt/A.java:4: JML assertion is false"
                );
    }

    @Test public void testInitializer() {
        helpRacText("tt.A",
                """
                package tt; public class A { public static void main(String[] args) {  }
                 { //@ assert false;
                 } }
                """
                ); // The assert is not executed
    }

    @Test public void testInitializer2() {
        helpRacText("tt.A",
                """
                package tt; public class A { public static void main(String[] args) { A a = new A(); System.out.println("END"); }
                 {  //@ assert false;
                  \s
                 } }
                """
                ,"/tt/A.java:2: JML assertion is false"
                ,"END");
    }

    @Test public void testInitializer2a() {
        helpRacText("tt.A",
                """
                package tt; public class A { public static void main(String[] args) { A a = new A(); System.out.println("END"); }
                  }
                """
                ,"END");
    }

    @Test public void testInitializer3() {
        helpRacText("tt.A",
                """
                package tt; public class A { public static void main(String[] args) {  }
                 static { //@ assert false;
                 } }
                """
                ,"/tt/A.java:2: JML assertion is false");
    }

    @Test
    public void testChangedParam() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ ensures \\result == i;
                  public static int m1bad(int i) {
                    return (i+=1) ;
                  }
                  //@ ensures \\result == i+1;
                  public static int m1good(int i) {
                    return (i+=1) ;
                  }
                  public static void main(String ... args) {
                    m1good(2);
                    m1bad(4);
                  }
                }
                """
                ,"/tt/TestJava.java:4: JML postcondition is false"
                ,"/tt/TestJava.java:3: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:13: JML postcondition is false"
                ,"/tt/TestJava.java:3: Associated declaration: /tt/TestJava.java:13:"
                );
    }

    @Test public void testSynchronized() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { new A().m(); }
                 public void m() { int i;
                 synchronized (this) { i = 0; }
                }}
                """
                );
    }

    @Test public void testForEach3() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { java.util.List<Integer> list = new java.util.LinkedList<Integer>(); list.add(0); m(list); }static void m(java.util.List<Integer> list) {
                 int sum = 0;
                //@ loop_invariant sum >= 0;
                for (int o: list) {  sum += o; } \s
                //@ assert sum >= 0;
                }}
                """
                );
    }

    @Test public void testForEach3bad() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { java.util.List<Integer> list = new java.util.LinkedList<Integer>(); list.add(0); m(list);}static void m(java.util.List<Integer> list) {
                 int sum = 0;
                //@ loop_invariant sum >= 0;
                for (int o: list) {  sum += o; } \s
                //@ assert sum > 0;
                }}
                """
                ,"/tt/A.java:5: JML assertion is false"
                );
    }

    @Test public void testForEach4() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { Integer[] aa = new Integer[]{1,2,3}; m(aa); }static void m(Integer[] list) {
                 int sum = 0;
                //@ loop_invariant sum >= 0;
                for (int o: list) { /*@ assume o >= 0; */ sum += o; } \s
                //@ assert sum >= 0;
                }}
                """
                );
    }

    @Test public void testForEach4bad() {
        helpRacText("tt.A",
                """
                package tt; class A { public static void main(String[] args) { Integer[] aa = new Integer[]{0,0,0}; m(aa); }static void m(Integer[] list) {
                 int sum = 0;
                //@ loop_invariant sum >= 0;
                for (int o: list) { /*@ assume o >= 0; */ sum += o; } \s
                //@ assert sum > 0;
                }}
                """
                ,"/tt/A.java:5: JML assertion is false"
                );
    }
    
    @Test
    public void testOldClause() {
        helpRacText("tt.TestJava",
                  """
                  package tt;
                  public class TestJava {
                    public static void main(String[] args) {
                      k = 5;
                      m(6);
                      k = 6;
                      m(6);
                    }
                    static public int k;
                    //@ old int kk = k;
                    //@ requires i > kk;
                    //@ assignable k;
                    //@ ensures k == i+1;
                    //@ ensures kk == 5;
                    //@ also
                    //@ old int kkk = k+1;
                    //@ requires i < kkk;
                    //@ assignable k;
                    //@ ensures k == i-1;
                    //@ ensures kkk == 7;
                    static public void m(int i) {
                      if (i>k) k = i+1; else k = i-1;
                    }
                  }
                  """
                 );
        
    }
    
    @Test
    public void testOldClause1() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava { public static void main(String[] args) { m(6); k = 6; m(6); }
                  static public int k = 5;
                  //@ old int kk = k;
                  //@ requires i > kk;
                  //@ assignable k;
                  //@ ensures k == i+1;
                  //@ ensures kk == 5;
                  //@ also
                  //@ old int kk = k+1;
                  //@ requires i < kk;
                  //@ assignable k;
                  //@ ensures k == i-1;
                  //@ ensures kk == 7;
                  static public void m(int i) {
                     if (i>k) k = i+1; else k = i-1;
                  }
                }
                """ // Purposely duplicating the name of the old variable (kk)
                );

    }

    @Test
    public void testOldClause2() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava { public static void main(String[] args) { m(6); k = 6; m(4); }
                  static public int k = 5;
                  //@ old int kk = k;
                  //@ {| requires i > kk;
                  //@    assignable k;
                  //@    ensures k == i+1;
                  //@    ensures kk == 5;
                  //@ also
                  //@    requires i < kk;
                  //@    assignable k;
                  //@    ensures k == i-1;
                  //@    ensures kk == 6;
                  //@ |}
                  static public void m(int i) {
                     if (i>k) k = i+1; else k = i-1;
                  }
                }
                """
                );

    }

    @Test
    public void testShowStatement() {
        expectedExit = 0;
        addOptions("--code-math=bigint","--method=m");
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava  {
                  public static void main(String[] args) { m(3,-8); }
                  //@ public normal_behavior
                  //@   requires true;
                  public static void m(int i, int j) {
                     //@ show i, j+1;
                     int k = i+j;
                     //@ show k;
                     //@ assert k > 0;
                     int m = i-j;
                     //@ show m,k;
                     //@ assert m > 0;
                  }
                }
                """
                ,"LABEL JMLSHOW_1 = 3"
                ,"LABEL JMLSHOW_2 = -7"
                ,"LABEL JMLSHOW_3 = -5"
                ,"/tt/TestJava.java:10: JML assertion is false"
                ,"LABEL JMLSHOW_4 = 11"
                ,"LABEL JMLSHOW_5 = -5"
                );
    }
    
    @Test
    public void testIsArray() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String[] args) {
                    int i;
                    Object oo = new Object();
                    int[] x = new int[1];
                    Object o = new Object[2];
                    Object[] oa = new Object[2];

                    //@ assert  \\isarray(\\typeof(x));
                    //@ assert  \\isarray(\\type(int[]));
                    //@ assert  \\isarray(\\typeof(o));
                    //@ assert  \\isarray(\\type(Object[]));
                    //  assert !\\isarray(\\typeof(i));  // Cannot apply typeof to a value of primitive type
                    //@ assert !\\isarray(\\type(int));
                    //@ assert !\\isarray(\\typeof(oo));
                    //@ assert !\\isarray(\\type(Object));

                    //@ assert \\isarray(x.getClass());
                    //@ assert \\isarray(int[].class);
                    //@ assert \\isarray(o.getClass());
                    //@ assert \\isarray(Object[].class);
                    //  assert !\\isarray(i.getClass()); // Invalid syntax
                    //@ assert !\\isarray(int.class);
                    //@ assert !\\isarray(oo.getClass());
                    //@ assert !\\isarray(Object.class);
                    System.out.println("DONE");
                  }
                }
                """
                ,"DONE"
                );
        
    }
    
    @Test
    public void testIsArrayN() {
        expectedExit = 0;
        helpRacText("tt.TestJava",
                """
                package tt;
                //@ nullable_by_default
                public class TestJava {
                  public static void main(String[] args) {
                    Class<?> n = null;
                    //@ assert \\isarray(n);
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: JML actual argument may not be null"
                ,"/tt/TestJava.java:6: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot invoke \"java.lang.Class.isArray()\" because \"<local4>\" is null"
                );
        
    }

    // If tests are added here, add them also in the corresponding esc tests (currently escall3.testElemTypeN)
    @Test
    public void testElemTypeN() {
        helpRacText("tt.TestJava",
                """
                package tt;
                //@ nullable_by_default
                public class TestJava {
                  public static void main(String[] args) {
                    Object o = new Object();
                    Class<?> n = null;
                    try {
                      //@ assert \\elemtype(n) ==\\type(Object);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                    try {
                      //@ assert \\elemtype(null) == \\typeof(o);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                    try {
                      Integer i = 0;
                      //@ assert \\elemtype(i) == \\typeof(o);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                    try {
                      int i = 0;
                      //@ assert \\elemtype(\\typeof(i)) == \\typeof(o);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                    try {
                      //@ assert \\elemtype(\\type(Integer)) == \\typeof(o);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                    try {
                      //@ assert \\elemtype(\\type(int)) == \\typeof(o);
                    } catch (Exception e) {
                      System.out.println(e);
                    }
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: JML actual argument may not be null"
                ,"/tt/TestJava.java:8: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot invoke \"Object.getClass()\" because \"<local7>\" is null"
                ,"/tt/TestJava.java:13: verify: JML actual argument may not be null"
                ,"/tt/TestJava.java:13: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.NullPointerException: Cannot invoke \"Object.getClass()\" because \"null\" is null"
                ,"/tt/TestJava.java:19: verify: JML actual argument has an illegal value"
                ,"/tt/TestJava.java:19: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.IllegalArgumentException: Calling \\elemtype on a value that is not an (or does not have) array type: java.lang.Integer"
                ,"/tt/TestJava.java:25: verify: JML actual argument has an illegal value"
                ,"/tt/TestJava.java:25: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.IllegalArgumentException: Calling \\elemtype on a value that is not an (or does not have) array type: int"
                ,"/tt/TestJava.java:30: verify: JML actual argument has an illegal value"
                ,"/tt/TestJava.java:30: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.IllegalArgumentException: Calling \\elemtype on a value that is not an (or does not have) array type: java.lang.Integer"
                ,"/tt/TestJava.java:35: verify: JML actual argument has an illegal value"
                ,"/tt/TestJava.java:35: verify: JML expression is undefined because its evaluation threw an exception"
                ,"    java.lang.IllegalArgumentException: Calling \\elemtype on a value that is not an (or does not have) array type: int"
                );
    }

    // If tests are added here, add them also in the corresponding esc tests (currently escall3.testElemType)
    @Test
    public void testElemType() {
        helpRacText("tt.TestJava",
                """
                package tt;
                //@ nullable_by_default
                public class TestJava {
                  public static void main(String[] args) {
                    Object o = new Object();
                    Object oo = new Object[2];
                    Object[] oa = new Object[2];
                    Object[] ob = new Integer[2];
                    // \\TYPE argument
                    //@ show \\elemtype(\\typeof(oo));
                    //@ assert \\elemtype(\\typeof(oa)) == \\typeof(o);
                    // Object argument
                    //@ show \\elemtype(oa);
                    //@ show \\elemtype(oo);
                    //@ assert \\elemtype(oo) == \\typeof(o);
                    //@ show \\elemtype(ob);
                    //@ assert \\elemtype(ob) == \\type(Integer);
                    //@ assert \\elemtype(\\type(Integer[])) == \\type(Integer);
                    //@ assert \\elemtype(\\type(int[])) == \\type(int);
                  }
                }
                """
                ,"LABEL JMLSHOW_1 = java.lang.Object"
                ,"LABEL JMLSHOW_2 = java.lang.Object"
                ,"LABEL JMLSHOW_3 = java.lang.Object"
                ,"LABEL JMLSHOW_4 = java.lang.Integer"
                );
    }
    
    @Test public void testElemTypeMod() {
        expectedExit = 1;
        helpRacText("tt.TestJava",
                """
                package tt; public class TestJava { public static void main(String[] args) {
                //@ ghost nullable \\TYPE tt;
                }}
                """
                ,"/tt/TestJava.java:2: error: the type modifier/annotation is not permitted on a primitive type: \\TYPE",11
                );

    }
    
    @Test
    public void testReturn() {
        helpRacText("RET",
                """
                public class RET {
                  public static void main(String ... args) {
                    m(null);
                  }
                  public static /*@ non_null */ Object m(/*@ nullable */ Object o) {
                    return o;
                  }
                }
                """
                ,"/RET.java:5: verify: JML null return value from method m"
                ,"/RET.java:5: verify: Associated declaration: /RET.java:5:"
                ,"/RET.java:3: verify: JML null return value from method m(java.lang.@org.jmlspecs.annotation.Nullable Object), checked in caller main(java.lang.String...)"
                ,"/RET.java:5: verify: Associated declaration: /RET.java:3:"
                );
    }

    // RAC reports a non_null loop variable over an array whose elements may be null (#1399)
    @Test
    public void gitbug1399_NullElement() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    /*@ nullable */ Object[] b = new Object[2];
                    for (/*@ non_null */ Object o : b) { }
                    System.out.println("END");
                  }
                }
                """
                ,"/tt/TestJava.java:5: warning: o is non_null but the type of b allows null array elements",33
                ,"/tt/TestJava.java:5: JML array elements may be null where non-null elements are required"
                ,"END"
                );
    }

    // With --rac-java-checks, RAC reports a negative array size in a JML expression (#1399)
    @Test
    public void gitbug1399_UndefinedNegativeSize() {
        addOptions("--rac-java-checks");
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  public static void main(String... args) {
                    m(-1);
                    System.out.println("END");
                  }
                  //@ requires (new int[k]).length >= 0;
                  public static void m(int k) { }
                }
                """
                ,"/tt/TestJava.java:7: JML expression is undefined because of a negative array size"
                ,"JML undefined precondition - exception thrown"
                ,"java.lang.NegativeArraySizeException: -1"
                ,"\tat tt.TestJava.main(TestJava.java:7)"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"/tt/TestJava.java:8: Associated declaration: /tt/TestJava.java:4:"
                ,"/tt/TestJava.java:7: JML expression is undefined because of a negative array size"
                ,"Runtime exception while evaluating preconditions - preconditions are undefined in JML"
                ,"java.lang.NegativeArraySizeException: -1"
                ,"\tat tt.TestJava.m(TestJava.java:7)"
                ,"\tat tt.TestJava.main(TestJava.java:4)"
                ,"END"
                );
    }

    // RAC compiles method references of each kind, and checks the referenced method's specs (#1402)
    @Test
    public void gitbug1402() {
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.*;
                public class TestJava {
                  //@ requires i >= 0;
                  public static int id(int i) { return i; }
                  public int k = 5;
                  public int add(int i) { return i + k; }
                  public static void main(String... args) {
                    IntUnaryOperator f = TestJava::id;
                    System.out.println(f.applyAsInt(1));
                    Function<Integer,Integer> g = TestJava::id;
                    System.out.println(g.apply(2));
                    TestJava t = new TestJava();
                    IntUnaryOperator h = t::add;
                    System.out.println(h.applyAsInt(3));
                    Supplier<TestJava> s = TestJava::new;
                    System.out.println(s.get().k);
                    Function<String,Integer> len = String::length;
                    System.out.println(len.apply("abcd"));
                    IntFunction<int[]> a = int[]::new;
                    System.out.println(a.apply(6).length);
                    Function<String,String> fmt = String::format;
                    System.out.println(fmt.apply("x"));
                    System.out.println(f.applyAsInt(-1));
                    System.out.println("END");
                  }
                }
                """
                ,"1"
                ,"2"
                ,"8"
                ,"5"
                ,"4"
                ,"6"
                ,"x"
                ,"/tt/TestJava.java:4: JML precondition is false"
                ,"-1"
                ,"END"
                );
    }

    // Method references that are arguments of a method or constructor call (#1402)
    @Test
    public void gitbug1402args() {
        helpRacText("tt.TestJava",
                """
                package tt;
                import java.util.function.*;
                public class TestJava {
                  static void b1() { System.out.println("b1"); }
                  static void b1(int i) { System.out.println("b1 " + i); }
                  static void run(Runnable r) { r.run(); }
                  static int apply(IntUnaryOperator f, int i) { return f.applyAsInt(i); }
                  static <T,R> R map(Function<T,R> f, T t) { return f.apply(t); }
                  static void all(Runnable... rs) { for (Runnable r: rs) r.run(); }
                  //@ requires i >= 0;
                  static int id(int i) { return i; }
                  int k = 5;
                  int add(int i) { return i + k; }
                  TestJava() {}
                  TestJava(Runnable r) { r.run(); }
                  public static void main(String... args) {
                    run(TestJava::b1);
                    new TestJava(TestJava::b1);
                    all(TestJava::b1, TestJava::b1);
                    System.out.println(apply(TestJava::id, 1));
                    System.out.println(apply(new TestJava()::add, 3));
                    System.out.println(map(String::length, "abcd"));
                    System.out.println(map(TestJava::id, 6));
                    System.out.println(map(int[]::new, 7).length);
                    System.out.println(apply(TestJava::id, -1));
                    System.out.println("END");
                  }
                }
                """
                ,"b1"
                ,"b1"
                ,"b1"
                ,"b1"
                ,"1"
                ,"8"
                ,"4"
                ,"6"
                ,"7"
                ,"/tt/TestJava.java:10: JML precondition is false"
                ,"-1"
                ,"END"
                );
    }
}
