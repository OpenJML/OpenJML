package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** ESC of user overrides of toString and hashCode against Object.jml, whose postconditions refer to the model
 * field modelString and the model method theHashCode(): an override verifies once its class represents modelString
 * (or declares toStringModeled false), or defines theHashCode() */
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
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:197:) in method toString",32
                ,"$SPECS/java/lang/Object.jml:197: verify: Associated declaration: /tt/TestJava.java:5:",15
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
                ,"/tt/TestJava.java:4: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:197:) in method toString",32
                ,"$SPECS/java/lang/Object.jml:197: verify: Associated declaration: /tt/TestJava.java:4:",15
                );
    }

    /** #1130: without a definition of theHashCode(), the inherited postcondition cannot be established */
    @Test
    public void testHashCodeUndefined() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int x;
                    @Override
                    public int hashCode() { return x; }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:75:) in method hashCode",29
                ,"$SPECS/java/lang/Object.jml:75: verify: Associated declaration: /tt/TestJava.java:5:",13
                );
    }

    /** #1130, #1255: with theHashCode() defined, a hashCode override verifies */
    @Test
    public void testHashCodeDefined() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int x; //@ in equalityState;
                    /*@ also public normal_behavior
                      @   reads this.equalityState;
                      @   ensures \\result == x;
                      @ public model pure int theHashCode();
                      @*/
                    @Override
                    public int hashCode() { return x; }
                }
                """
                );
    }
}
