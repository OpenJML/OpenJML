package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** ESC of user overrides of toString and hashCode against Object.jml, whose postconditions refer to the model
 * fields modelString and theHashCode: an override verifies once its class represents the model field (or, for
 * toString, declares toStringModeled false) */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escObjectMethods extends EscBase {

    /** #1010: without a represents clause for modelString, the inherited postcondition cannot be established */
    @Test
    public void testToStringNoRepresents() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    int a;
                    @Override
                    public String toString() { return "" + a; }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:205:) in method toString",32
                ,"$SPECS/java/lang/Object.jml:205: verify: Associated declaration: /tt/TestJava.java:5:",11
                );
    }

    /** #1010: with a represents clause for modelString, a toString override verifies */
    @Test
    public void testToStringRepresents() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    int a; //@ in modelString;
                    //@ private represents modelString = ("" + a).chars;
                    @Override
                    public String toString() { return "" + a; }
                }
                """
                );
    }

    /** #1010: a class can opt out of modelString with toStringModeled = false and give toString a weaker spec */
    @Test
    public void testToStringNotModeled() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    int a, b;
                    //@ public represents toStringModeled = false;

                    //@ also public normal_behavior
                    //@   ensures \\result.length() > 2;
                    @Override
                    public String toString() { return "<" + a + "," + b + ">"; }
                }
                """
                );
    }

    /** #1010: callers cannot relate toString's result to modelString for a class that opted out, but can for one
     * that represents modelString */
    @Test
    public void testToStringModeledCallers() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    static class B {
                        //@ public represents toStringModeled = false;
                        @Override
                        public String toString() { return "b"; }
                    }
                    static class C {
                        int a; //@ in modelString;
                        //@ private represents modelString = ("" + a).chars;
                        @Override
                        public String toString() { return "" + a; }
                    }
                    public void viaB(B b) {
                        String s = b.toString();
                        //@ check s.chars == b.modelString;
                    }
                    public void viaC(C c) {
                        String s = c.toString();
                        //@ check s.chars == c.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:16: verify: The prover cannot establish an assertion (Assert) in method viaB",13
                );
    }

    /** #1010: Object.getClass is a helper, so a represents clause can use getClass().getName() */
    @Test
    public void testToStringGetClassRepresents() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    private final String tag; //@ in modelString;
                    //@ private represents modelString = getClass().getName().chars + tag.chars;
                    public TestJava(String tag) { this.tag = tag; }
                    @Override
                    public String toString() { return getClass().getName() + tag; }
                }
                """
                );
    }

    /** #1130: Class.getName does not throw, so only the modelString postcondition fails (no ExceptionalPostcondition) */
    @Test
    public void testToStringGetName() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    @Override
                    public String toString() { return getClass().getName() + "[x]"; }
                }
                """
                ,"/tt/TestJava.java:4: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:205:) in method toString",32
                ,"$SPECS/java/lang/Object.jml:205: verify: Associated declaration: /tt/TestJava.java:4:",11
                );
    }

    /** #1130: without a represents clause for theHashCode, the inherited postcondition cannot be established */
    @Test
    public void testHashCodeNoRepresents() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int x;
                    @Override
                    public int hashCode() { return x; }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:81:) in method hashCode",29
                ,"$SPECS/java/lang/Object.jml:81: verify: Associated declaration: /tt/TestJava.java:5:",13
                );
    }

    /** #1130: with a represents clause for theHashCode, a hashCode override verifies */
    @Test
    public void testHashCodeRepresents() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int x; //@ in theHashCode;
                    //@ private represents theHashCode = x;
                    @Override
                    public int hashCode() { return x; }
                }
                """
                );
    }
}
