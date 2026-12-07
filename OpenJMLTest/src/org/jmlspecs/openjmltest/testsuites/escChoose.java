package org.jmlspecs.openjmltest.testsuites;
import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

// ESC of choose and repeat statements (#868)
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escChoose extends EscBase {

    @Override
    public void setUp() throws Exception {
        super.setUp();
    }

    @Test public void testChoose() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int i) {
                        //@ ghost int g;
                        //@ choose { i < 0 -> set g = -1; or i > 0 -> set g = 1; or i == 0 -> { set g = 0; } }
                        //@ check g == (i > 0 ? 1 : i == 0 ? 0 : -1);
                    }
                }
                """
                );
    }

    // Without an else, some guard must hold
    @Test public void testChooseNoAlternative() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int i) {
                        //@ ghost int g;
                        //@ choose { i < 0 -> set g = -1; or i > 0 -> set g = 1; }
                    }
                    public void mok(int i) {
                        //@ ghost int g;
                        //@ choose { i < 0 -> set g = -1; or i >= 0 -> set g = 1; }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (ChooseNoAlternative) in method m",13
                );
    }

    // The else block runs exactly when no guard holds
    @Test public void testChooseElse() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int i) {
                        //@ ghost int g;
                        //@ choose { i < 0 -> set g = -1; or i > 0 -> set g = 1; else set g = 0; }
                        //@ check g == (i > 0 ? 1 : i == 0 ? 0 : -1);
                    }
                }
                """
                );
    }

    // Any alternative whose guard holds may be taken
    @Test public void testChooseNondeterministic() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int i) {
                        //@ ghost int g;
                        //@ choose { i >= 0 -> set g = 1; or i <= 0 -> set g = 2; or -> set g = 3; }
                        //@ check i > 0 ==> (g == 1 || g == 3);
                        //@ check i < 0 ==> (g == 2 || g == 3);
                        //@ check g != 3;
                    }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    // Every guard must be well-defined, whichever alternative is taken: here a.length even when a == null
    @Test public void testChooseGuardDefined() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int /*@ nullable */ [] a) {
                        //@ ghost int g;
                        //@ choose { a == null -> set g = 0; or a.length > 0 -> set g = 1; else set g = 2; }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (UndefinedNullDeReference) in method m",50
                );
    }

    // Actions may change ghost fields
    @Test public void testChooseGhostField() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ghost public int gf;
                    //@ assignable gf;
                    public void m(int i) {
                        //@ choose { i < 0 -> set gf = -1; else set gf = 1; }
                        //@ check i < 0 ? gf == -1 : gf == 1;
                    }
                }
                """
                );
    }

    @Test public void testRepeat() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ requires n >= 0;
                    public void m(int n) {
                        //@ ghost int g = n;
                        //@ loop_invariant g >= 0;
                        //@ loop_decreases g;
                        //@ repeat { g > 0 -> set g = g - 1; }
                        //@ check g == 0;
                    }
                }
                """
                );
    }

    // Without specifications, only the exit condition (no guard holds) is known after the loop
    @Test public void testRepeatNoSpecs() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int n) {
                        //@ ghost int g = n;
                        //@ repeat { g > 0 -> set g = g - 1; or g < -1 -> set g = g + 1; }
                        //@ check -1 <= g && g <= 0;
                        //@ check g == 0;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    @Test public void testRepeatInvariant() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ requires n >= 0;
                    public void m(int n) {
                        //@ ghost int g = n;
                        //@ loop_invariant g >= 0;
                        //@ repeat { g >= 0 && g < 10 -> set g = g - 1; }
                    }
                }
                """
                ,"/tt/TestJava.java:6: verify: The prover cannot establish an assertion (LoopInvariant) in method m",13
                );
    }

    @Test public void testRepeatBreakContinue() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ requires n >= 0;
                    public void m(int n) {
                        //@ ghost int g = n;
                        //@ ghost int c = 0;
                        //@ loop_invariant 0 <= g && g <= n && 0 <= c && c + g <= n;
                        //@ repeat { g > 0 -> { if (g == 5) break; set g = g - 1; if (g == 7) continue; set c = c + 1; } }
                        //@ check g == 0 || g == 5;
                        //@ check g == 0;
                    }
                }
                """
                ,"/tt/TestJava.java:10: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    // A decreases clause that does not decrease when the second alternative is taken
    @Test public void testRepeatDecreases() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    public void m(int n) {
                        //@ ghost int g = n;
                        //@ loop_decreases g;
                        //@ repeat { g > 0 -> set g = g - 1; or g == 3 -> {} }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (LoopDecreases) in method m",13
                );
    }
}
