package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Test;

/** This file contains miscellaneous cases that once were bugs.
    I made tests to reproduce them and test the fixes.  I leave
    them here just to make sure they do not reappear, though mostly
    they are simple situations. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class bugs extends TCBase {

    @Test
    public void testSF57() {
    	// Used to crash - note that the import is the only content of the file
    	helpTCText("A.java","import java.awt.geom.GeneralPath;\n");
    }

    @Test
    public void testMiscBug() {
        helpTCText("A.java","public class A { \n void m() { Object o = null; }}"
        );
    }

    @Test
    public void testMiscBug2() {
        helpTCText("A.java","public class A { \n void m(int j) { a.append((j+1) + q[j] ); } String N; StringBuffer a; int[] q; }"
        );
    }

    @Test
    public void testMiscBug3() {
        helpTCText("A.java","public class A { //@ ensures \\result[1].equals(b(c)); \n Object[] m(int j) { return null; } String N; StringBuffer a; int[] q; }"
        ,"/A.java:1: error: cannot find symbol\n  symbol:   variable c\n  location: class A",50);
    }

    /** Issue #1008: crashed in a javac (JDK 11-25) bug in deferred-attribution error recovery (#1011), now fixed */
    @Test
    public void gitbug1008() {
        helpTCText("A.java","public class A { //@ ensures equals(\\result.equals(b).c(p(0))); \n Object m(int j) { return null; } String b; StringBuffer a; int[] q; /*@ pure*/int p(int i) { return 0; }}"
                ,"/A.java:1: warning: A non-spec_pure method is being called where it is not permitted: java.lang.Object.equals(java.lang.@org.jmlspecs.annotation.Nullable Object)",51
                ,"/A.java:1: error: boolean cannot be dereferenced",54
                );
    }

    /** Issue #1015: a method reference to Character in a generic call gave false jml-lint warnings
     *  that the @Deprecated methods of Character.jml are not deprecated in the binary */
    @Test
    public void gitbug1015() {
        helpTCText("F.java","public class F { boolean m() { return \"ab\".chars().allMatch(Character::isDigit); } }"
                );
    }

    /** Issue #1011: the minimal plain-Java form of #1008 */
    @Test
    public void gitbug1011() {
        helpTCText("C.java","public class C {\n  boolean m() { return q(z.c(p(0))); }\n  boolean z;\n  int p(int i) { return 0; }\n  boolean q(Object o) { return true; }\n}"
                ,"/C.java:2: error: boolean cannot be dereferenced",27
                );
    }

    /** Issue #1011: OpenJDK's regression test for the same bug, JDK-8391547 (fixed in JDK 28 by commit d38846ab,
     *  test/langtools/tools/javac/recovery/AttrRecovery.java, testDereferencePrimitiveNull); a null receiver
     *  takes the same path as a primitive one. Variables renamed from '_', which needs JDK 22. */
    @Test
    public void gitbug1011null() {
        helpTCText("Test.java","""
                import java.math.BigDecimal;

                class Test {
                    void test(double v) {
                        BigDecimal a = BigDecimal.ONE.add(v.divide(BigDecimal.valueOf(100)));
                        BigDecimal b = BigDecimal.ONE.add(null.divide(BigDecimal.valueOf(100)));
                    }
                }
                """
                ,"/Test.java:5: error: double cannot be dereferenced",44
                ,"/Test.java:6: error: <nulltype> cannot be dereferenced",47
                );
    }

    /** Issue #1016: a declaration annotation on the type of an anonymous-class new expression is
     *  reported as misplaced, as by javac (it was an internal AssertionError) */
    @Test
    public void gitbug1016() {
        helpTCText("A.java","""
                import java.lang.annotation.*;
                @Retention(RetentionPolicy.RUNTIME) @Target(ElementType.TYPE) @interface X {}
                interface Foo {}
                class A { void m() { new @X Foo() {}; } }
                """
                // The error is found three times at the same position; javac's log reports it once (as on the command
                // line), but the test's diagnostic listener receives each
                ,"/A.java:4: error: annotation @X not applicable in this type context",26
                ,"/A.java:4: error: annotation @X not applicable in this type context",26
                ,"/A.java:4: error: annotation @X not applicable in this type context",26
                );
    }

    /** Issue #1016: valid type annotations on new expressions, anonymous classes included, and on type arguments */
    @Test
    public void gitbug1016a() {
        helpTCText("A.java","""
                import java.lang.annotation.*;
                @Target(ElementType.TYPE_USE) @interface TA {}
                interface Foo {}
                class A {
                    void m() {
                        Object o = new @TA Object();
                        String[] s = new @TA String[3];
                        Foo f = new @TA Foo() {};
                        Runnable r = new @TA Runnable() { public void run() {} };
                        java.util.List<@TA String> l = null;
                    }
                }
                """
                );
    }

    /** There was a problem with a JML keyword being unrecognized after a JML statement
    * because the keyword mode was not turned on soon enough
    * */
    @Test
    public void testMiscBug5() {
        helpTCText("A.java","public class A {  int p(A a) { \n/*@ set a = null; set a = null; */\n return 0; }}"
                ,"/A.java:2: error: The LHS in a set statement must be a ghost variable", 9
                ,"/A.java:2: error: The LHS in a set statement must be a ghost variable", 23
                );
    }

    /** A problem with backslashes in character literals because of the special
    * handling of backslashes - which has now all been simplified in the process
    * of fixing this problem */
    @Test
    public void testMiscBug6() {
        helpTCText("A.java","public class A { //@ requires '\\t' != '\\n'; \n void p() {  }}"
                );
    }

    /** A problem with backslashes in string literals because of the special
     * handling of backslashes - which has now all been simplified in the process
     * of fixing this problem */
    @Test
    public void testMiscBug7() {
        helpTCText("A.java","public class A { //@ requires \"\\tA\\\\B\" != null; \n void p() {  }}"
                );
    }

    /** Checking for mixed implications */
    @Test
    public void testMiscBug8() {
        helpTCText("A.java","public class A { //@ requires true ==> false <== true; \n void p() {  }}"
                ,"/A.java:1: error: ==> and <== operators may not be mixed without parentheses",46
                );
    }

    /** Checking for mixed implications */
    @Test
    public void testMiscBug8a() {
        helpTCText("A.java","public class A { //@ requires true <== false ==> true; \n void p() {  }}"
                ,"/A.java:1: error: ==> and <== operators may not be mixed without parentheses",46
                );
    }

    /** Check that 'this' is defined in interface specifications, and we can do \type of an interface name */
    @Test
    public void testMisc9() {
        helpTCText("A.java","public interface A { //@ ensures \\typeof(this) == \\type(A); \n void p();}"
                );
    }

    @Test
    public void testMisc10() {
        helpTCText("A.java","public interface A { //@ instance ghost int i; \n } class B implements A { void p(A a) { //@ set a.i = 0; \n}}"
                );
    }

    @Test
    public void testMisc11() {
        // Use the system specs
        helpTCText("A.java","public class A { private /*@ spec_public */ java.util.Vector pending; \n //@ public invariant pending.elementCount == 0; \n} "
                );
    }

    @Test
    public void testMisc12() {
        helpTCText("A.java","abstract public class A { Object x; \n //@ ensures \\old(a) == null;  \n abstract void m(A a);  \n} "
                );
    }

    @Test
    public void testMisc13() {
        helpTCText("A.java","abstract public class A { \n //@ signals (Exception) true; signals (Exception) true; \n  void m(A a) {}  \n} "
                );
    }

    @Test
    public void testMisc14() {
        helpTCText("A.java","abstract public class A { \n //@ signals (Exception e) true; signals (Exception e) true; \n  void m(A a) {}  \n} "
                );
    }

    @Test
    public void testMisc15() {
        helpTCText("A.java","abstract public interface A { \n //@ public model void m(); \n  \n} class B implements A {}"
                );
    }

    @Test
    public void testMisc16() {
        helpTCText("A.java","public class A { \n int i; //@ in j; model int j; \n} "
                );
    }

    @Test
    public void testMisc17() {
        helpTCText("A.java","public class A { \n int k = m; int m = 0; \n//@ ghost int i = j; ghost int j = 0; \n} "
                ,"/A.java:2: error: illegal forward reference",10
                ,"/A.java:3: error: illegal forward reference",19
                );
    }

    @Test
    public void testMisc18() {
        // FIXME - this sort of thing ought to fail - all Java keywords need to be in Java land
        // Actually - public can be in a model method or ghost field declaration...
        helpTCText("A.java",
                "public class A { /*@ public non_null */ Object j;  \n} "
                );
    }

    // Checks a bug in Arr whereby an unresolved method symbol fails to have
    // its tree.type field set
    // Note the \t is a purposeful typo - in the String it is a tab, though it
    // was intended to be a \\t... - a backslash.  As a tab it causes the unresolved
    // method name ype
    @Test
    public void testCollect() {
        helpTCText("A.java",
                """
                import java.util.Vector;
                public abstract class A extends java.io.InputStream implements Comparable<A> {
                  //@ invariant mm() && \type(Short) <:= \type(java.lang.Long);
                  public void m(java.lang.Integer i, Number b) {
                    Vector<Integer> v = new Vector<Integer>();
                    boolean bb = b instanceof Double ;
                    Object o = (Class<?>)v.getClass();

                  }
                  /*@ pure */
                  boolean mm() { return true; }
                }
                """
                ,"/A.java:3: error: cannot find symbol\n  symbol:   variable Short\n  location: class A",37
                ,"/A.java:3: error: cannot find symbol\n"
                		+ "  symbol:   class lang\n"
                		+ "  location: package java",57
                ,"/A.java:3: error: cannot find symbol\n"
                        + "  symbol:   class lang\n"
                        + "  location: package java",57
              );
    }

    // The duplicate error messages above and in the next two cases are a
    // Java artifact (see testCollect2). As an argument java.lang.Long must be
    // a value, so java.lang must be a type, not a package.  Since no
    // such package can be found, an error is reported.
    // However, since it is purely Java, we'll leave it alone.

    @Test
    public void testCollect2() {
        helpTCText("A.java",
                """

                public abstract class A extends java.io.InputStream implements Comparable<A> {
                  public boolean mm() { return m(java.lang.Long.TYPE) && m(java.lang.Long);}
                  /*@ pure */
                  public boolean m(Object i) {
                  }
                }
                """
                ,"/A.java:3: error: cannot find symbol\n"
                		+ "  symbol:   class lang\n"
                		+ "  location: package java",64
                ,"/A.java:3: error: cannot find symbol\n"
                        + "  symbol:   class lang\n"
                        + "  location: package java",64
              );
    }

    @Test
    public void testCollect3() {
        helpTCText("A.java",
                """

                public abstract class A extends java.io.InputStream implements Comparable<A> {
                  //@ public invariant m(java.lang.Long.TYPE) && m(java.lang.Long);
                  /*@ pure */
                  public boolean m(Object i) {
                  }
                }
                """
                ,"/A.java:3: error: cannot find symbol\n"
                		+ "  symbol:   class lang\n"
                		+ "  location: package java",56
                ,"/A.java:3: error: cannot find symbol\n"
                        + "  symbol:   class lang\n"
                        + "  location: package java",56
              );
    }
}
