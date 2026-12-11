package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escTrace extends EscBase {

    @Override
    public void setUp() throws Exception {
        captureOutput = true;
        checkOutput = false;
        super.setUp();
        addOptions("--subexpressions");
    }

    public static final String dir = "test/escTraceTests";

    /** This String declaration and assignment */
    @Test
    public void testSimpleTrace() {
        main.addOptions("--method=m1");
        helpEsc("tt.TestJava",
                """
                package tt;
                /*@ code_java_math */ public class TestJava {
                  public void m1(int i) {
                       int j = 5;
                       j = j + i;
                       //@ assert j != 7;
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (Assert) in method m1",12
                );
        String output = output();
        String error = errorOutput();
        Assert.assertEquals("Mismatched error output","",error);

        outputCompare.compareTextToMultipleFiles(output, dir, "testSimpleTrace-expected", dir + "/testSimpleTrace-actual");
   }

    // FIXME - the ??? is the trace values

    /** This String declaration and assignment */
    @Test
    public void testFieldTrace() {
        main.addOptions("-method=m1");
        helpEsc("tt.TestJava",
                """
                package tt;
                /*@ code_java_math */ public class TestJava {
                       int k;
                  public void m1(int i) {
                       k = 5 + i;
                       //@ assert k != 7;
                  }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (Assert) in method m1",12
                );
        String output = output();
        String error = errorOutput();
        Assert.assertEquals("Mismatched error output","",error);
        outputCompare.compareTextToMultipleFiles(output, dir, "testFieldTrace-expected", dir + "/testFieldTrace-actual");
    }

    /** This String declaration and assignment */
    @Test
    public void testEnsuresTrace() {
        main.addOptions("-method=m1");
        helpEsc("tt.TestJava",
                """
                package tt;
                /*@ code_java_math */ public class TestJava {
                       int k;
                  //@ requires i == 1;
                  //@ ensures \\result < i-i;
                  public int m1(int i) {
                       k = 5 + i;
                       return k * 2;
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:5:) in method m1",8
                ,"/tt/TestJava.java:5: verify: Associated declaration: /tt/TestJava.java:8:",7
                );
        String output = output();
        String error = errorOutput();
        Assert.assertEquals("Mismatched error output","",error);
        outputCompare.compareTextToMultipleFiles(output, dir, "testEnsuresTrace-expected", dir + "/testEnsuresTrace-actual");
    }

    /** This String declaration and assignment */
    @Test
    public void testEnsuresSafeTrace() {
        main.addOptions("-method=m1"); // Part of test
        helpEsc("tt.TestJava",
                """
                package tt;
                /*@ code_safe_math */ public class TestJava {
                       int k;
                  //@ requires i == Integer.MAX_VALUE;
                  //@ ensures \\result < 0;
                  public int m1(int i) {
                       k = 5 + i;
                       return k;
                  }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (ArithmeticOperationRange) in method m1: overflow in int sum",14
                );
        String output = output();
        String error = errorOutput();
        outputCompare.compareTextToMultipleFiles(output, dir, "testEnsuresSafeTrace-expected", dir + "/testEnsuresSafeTrace-actual");
        Assert.assertEquals("Mismatched error output","",error);
    }

    /** Operands of && and || are traced, in requires, ensures and code (#488);
     *  the unevaluated right operand of a short-circuited || is not. */
    @Test
    public void testShortCircuitTrace() {
        main.addOptions("--method=m1");
        helpEsc("tt.TestJava",
                """
                package tt;
                /*@ code_java_math */ public class TestJava {
                  //@ requires x == 1 && y == 2;
                  //@ requires x == 1 || y == 5;
                  //@ ensures \\result == y && \\result == x;
                  public int m1(int x, int y) {
                       boolean b = x < y && y < 3;
                       return y;
                  }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:5:) in method m1",8
                ,"/tt/TestJava.java:5: verify: Associated declaration: /tt/TestJava.java:8:",7
                );
        String output = output();
        Assert.assertEquals("Mismatched error output","",errorOutput());
        for (String v: new String[]{
                "x == 1\t === true", "y == 2\t === true",
                "x < y\t === true", "y < 3\t === true",
                "\\result == y\t === true", "\\result == x\t === false",
                "\\result == y && \\result == x\t === false"}) {
            Assert.assertTrue("Missing trace value: " + v + "\n" + output, output.contains("VALUE: " + v));
        }
        Assert.assertFalse("Traced unevaluated operand\n" + output, output.contains("VALUE: y == 5"));
    }

    /** Each specification case, inherited ones included, is headed by its precondition's value, at its first
     *  requires clause; requires clauses after a false one are not traced, nor is the synthesized 'requires true';
     *  only postconditions of cases with true preconditions are traced (#488). x is forced to 7. */
    @Test
    public void testSpecCaseTrace() {
        helpEsc("A",
                """
                public class A {
                    //@ requires x > 0;
                    //@ ensures \\result > 0;
                    //@ also
                    //@ requires x < 0;
                    //@ ensures \\result < 0;
                    public int m(int x) {
                        return x;
                    }
                }
                class B extends A {
                    //@ also
                    //@ requires x == 5;
                    //@ requires x > 6;
                    //@ ensures \\result == 6;
                    //@ also
                    //@ requires x == 7;
                    //@ ensures \\result == 0;
                    public int m(int x) {
                        return x;
                    }
                }
                """
                ,"/A.java:20: verify: The prover cannot establish an assertion (Postcondition: /A.java:18:) in method m",9
                ,"/A.java:18: verify: Associated declaration: /A.java:20:",9
                );
        String output = output();
        Assert.assertEquals("Mismatched error output","",errorOutput());
        for (String s: new String[]{
                "/A.java:2: \tSpecification case: precondition holds",
                "/A.java:5: \tSpecification case: precondition does not hold",
                "/A.java:13: \tSpecification case: precondition does not hold",
                "/A.java:17: \tSpecification case: precondition holds",
                "ensures \\result > 0;", "ensures \\result == 0;"}) {
            Assert.assertTrue("Missing trace line: " + s + "\n" + output, output.contains(s));
        }
        for (String s: new String[]{"requires true;", "requires x > 6;", "ensures \\result < 0;", "ensures \\result == 6;"}) {
            Assert.assertFalse("Unexpected trace line: " + s + "\n" + output, output.contains(s));
        }
    }

    /** Nested specification cases repeat the enclosing requires clause, each with its own header (#488).
     *  Checks the trace of the failure with x == 0. */
    @Test
    public void testNestedSpecCaseTrace() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ requires x == 0;
                  //@ ensures \\result == 1;
                  //@ also
                  //@ requires x > 1;
                  //@ {|
                  //@    requires x > 100;
                  //@    ensures \\result == 3;
                  //@ also
                  //@    requires x < 50;
                  //@    ensures \\result == 4;
                  //@ |}
                  public int m1(int x) {
                    return 7;
                  }
                }
                """
                // z3 reports these in this order; cvc5 in the reverse order
                ,anyorder(
                  seq("/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:12:) in method m1",5
                     ,"/tt/TestJava.java:12: verify: Associated declaration: /tt/TestJava.java:15:",10)
                  ,seq("/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:9:) in method m1",5
                     ,"/tt/TestJava.java:9: verify: Associated declaration: /tt/TestJava.java:15:",10)
                  ,seq("/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:4:) in method m1",5
                     ,"/tt/TestJava.java:4: verify: Associated declaration: /tt/TestJava.java:15:",7)
                )
                );
        Assert.assertEquals("Mismatched error output","",errorOutput());
        String trace = null;
        for (String t: output().split("TRACE of ")) if (t.contains("ensures \\result == 1;")) trace = t;
        Assert.assertNotNull("No trace for the failure with x == 0\n" + output(), trace);
        Assert.assertTrue(trace, trace.contains("/tt/TestJava.java:3: \tSpecification case: precondition holds"));
        Assert.assertEquals(trace, 2, trace.split("/tt/TestJava.java:6: \tSpecification case: precondition does not hold", -1).length - 1);
        Assert.assertEquals(trace, 2, trace.split("VALUE: x > 1\t === false", -1).length - 1);
        for (String s: new String[]{"requires true;", "requires x > 100;", "requires x < 50;"}) {
            Assert.assertFalse("Unexpected trace line: " + s + "\n" + trace, trace.contains(s));
        }
    }

    /** Variables read in Java code are traced with their values at that point (#488): j is 5 in its
     *  declaration and in j + i, then 7 in j > i and in the assert. */
    @Test
    public void testCodeVariableTrace() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  /*@ code_java_math */ public void m1(int i) {
                    int j = 5;
                    j = j + i;
                    boolean b = j > i;
                    //@ assert j != 7;
                  }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Assert) in method m1",9
                );
        String output = output();
        Assert.assertEquals("Mismatched error output","",errorOutput());
        Assert.assertTrue(output, output.contains("VALUE: i\t === 2"));
        Assert.assertEquals(output, 2, output.split("VALUE: j\t === 5", -1).length - 1);
        Assert.assertEquals(output, 2, output.split("VALUE: j\t === 7", -1).length - 1);
    }
}
