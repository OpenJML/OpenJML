package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.RacBase;
import org.junit.Test;

/** RAC of choose and repeat statements (#868): the first alternative whose guard holds is taken */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class racChoose extends RacBase {

    @Override
    public void setUp() throws Exception {
        super.setUp();
        addOptions("--rac-show-source=line");
    }

    @Test public void testChooseFirstTrue() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(0);
                        m(5);
                        m(-5);
                        System.out.println("END");
                    }
                    static void m(int i) {
                        //@ ghost int g = 0;
                        //@ choose { i >= 0 -> set g = 1; or i <= 0 -> set g = 2; or -> set g = 3; }
                        //@ check g == (i >= 0 ? 1 : 2);
                        //@ check g == 1;
                    }
                }
                """
                // only m(-5) fails: m(0) takes the first alternative, though the second is also enabled
                ,"/tt/TestJava.java:13: verify: JML assertion is false"
                ,"END"
                );
    }

    @Test public void testChooseElse() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(0);
                        m(5);
                        System.out.println("END");
                    }
                    static void m(int i) {
                        //@ ghost int g = 0;
                        //@ choose { i > 0 -> set g = 1; else set g = 2; }
                        //@ check g == (i > 0 ? 1 : 2);
                    }
                }
                """
                ,"END"
                );
    }

    // With no else and no guard true, execution aborts with an error
    @Test public void testChooseAbort() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(5);
                        try {
                            m(0);
                            System.out.println("NOT ABORTED");
                        } catch (org.jmlspecs.runtime.JmlAssertionError e) {
                            System.out.println("ABORTED " + e.getMessage());
                        }
                        System.out.println("END");
                    }
                    static void m(int i) {
                        //@ ghost int g = 0;
                        //@ choose { i > 0 -> set g = 1; or i < 0 -> set g = 2; }
                    }
                }
                """
                ,"ABORTED /tt/TestJava.java:15: verify: JML no guard of a choose statement holds, and there is no else block"
                ,"END"
                );
    }

    @Test public void testRepeat() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(7);
                        m(-3);
                        System.out.println("END");
                    }
                    static void m(int n) {
                        //@ ghost int g = n;
                        //@ ghost int steps = 0;
                        //@ loop_invariant g >= -3;
                        //@ repeat { g > 0 -> { set g = g - 1; set steps = steps + 1; } or g < 0 -> { set g = g + 1; set steps = steps + 10; } }
                        //@ check g == 0 && steps == (n > 0 ? n : -10 * n);
                    }
                }
                """
                ,"END"
                );
    }

    @Test public void testRepeatInvariant() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(2);
                        System.out.println("END");
                    }
                    static void m(int n) {
                        //@ ghost int g = n;
                        //@ loop_invariant g >= 1;
                        //@ repeat { g > 0 -> set g = g - 1; }
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: JML loop invariant is false at end of loop body"
                ,"/tt/TestJava.java:9: verify: JML assumed loop invariant is false at beginning of loop body"
                ,"/tt/TestJava.java:9: verify: JML loop invariant is false after exiting loop"
                ,"END"
                );
    }

    // Weights 1, 10, 100 record which steps ran: break at g == 5, skip the increment when continuing at g == 7
    @Test public void testRepeatBreakContinue() {
        helpRacText("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public static void main(String... args) {
                        m(9);
                        m(3);
                        System.out.println("END");
                    }
                    static void m(int n) {
                        //@ ghost int g = n;
                        //@ ghost int c = 0;
                        //@ repeat { g > 0 -> { if (g == 5) break; set g = g - 1; if (g == 7) continue; set c = c + 1; } }
                        //@ check n == 9 ==> (g == 5 && c == 3);
                        //@ check n == 3 ==> (g == 0 && c == 3);
                    }
                }
                """
                ,"END"
                );
    }
}
