package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** ESC of user overrides of Object's methods against the inherited specifications in Object.jml */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escObjectMethods extends EscBase {

    /** #1010: an override of toString need not establish anything about modelString */
    @Test
    public void testToStringOverride() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    int a;
                    @Override
                    public String toString() { return "" + a; }
                }
                """
                );
    }

    /** #1130: Class.getName does not throw, so a toString using it meets Object's normal_behavior */
    @Test
    public void testToStringGetName() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    @Override
                    public String toString() { return getClass().getName() + "[x]"; }
                }
                """
                );
    }

    /** #1130: an override of hashCode need not represent theHashCode, and a pure method may call hashCode */
    @Test
    public void testHashCode() {
        main.addOptions("--check-feasibility=exit");
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public int x;
                    @Override
                    public int hashCode() { return x; }

                    //@ pure
                    public boolean m(String s) { return s.hashCode() == 0; }

                    public void det(Object o, TestJava t, String s) {
                        //@ check o.hashCode() == o.hashCode();
                        //@ check t.hashCode() == t.hashCode();
                        //@ check s.hashCode() == s.hashCode();
                        //@ check java.util.Objects.hashCode(o) == o.hashCode();
                    }
                }
                """
                );
    }
}
