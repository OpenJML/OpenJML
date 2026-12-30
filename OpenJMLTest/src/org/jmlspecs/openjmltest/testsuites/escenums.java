package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escenums extends EscBase {

    @Test
    public void testBasicEnum() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public enum TestJava { AA
                }
                """
                );
    }
    
    @Test
    public void testBasicEnum2() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public enum TestJava { AA, BB, CC
                }
                """
                );
    }
    
    @Test
    public void testUseEnum() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       //@ assert Z.AA != Z.BB;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2() {
        addOptions("--warn=missing-measured-by");
        helpEsc("tt.TestJava",
                """
                package tt;
                enum Z { AA, BB, CC }
                public class TestJava {
                    public void mmm() {
                       Z ee = Z.AA;
                       //@ assert Z.AA == ee;
                       mmm(); // to put in a havoc everything
                       //@ assert Z.AA == ee && ee != Z.BB;
                    }
                }
                """
                ,"/tt/TestJava.java:7: warning: [missing-measured-by] Method mmm() is called recursively, but a specification case has no measured_by clause",11
                ,"/tt/TestJava.java:4: warning: Associated declaration: /tt/TestJava.java:7:",17
                );
    }
    
    @Test
    public void testUseEnum2a() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       //@ assert Z.AA == Z.AA;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2b() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       //@ assert Z.AA != null;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2c() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       //@ assert Z.AA instanceof Z;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2d() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       //@ assert Z.AA != Z.BB;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2e() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(/* nullable */ Z ee) {
                       //@ assert ee == null || ee == Z.AA || ee == Z.BB || ee == Z.CC;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2f() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(/* non_null */ Z ee) {
                       //@ assume ee != Z.AA ;
                       //@ assume ee != Z.CC ;
                       //@ assert ee == Z.BB ;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum2g() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(/* non_null */ Z ee) {
                       //@ assume ee != Z.AA ;
                       //@ assume ee != Z.CC ;
                       //@ assert ee != Z.BB ;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Assert) in method m",12
                );
    }
    
    @Test
    public void testUseEnum2h() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(/* non_null */ Z ee) {
                       Object o = ee;
                       //@ assert o instanceof Z ;
                       //@ assert o instanceof Integer ;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Assert) in method m",12
                );
    }
    
    @Test
    public void testUseEnum3() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m() {
                       Object o = new Object();
                       //@ assert Z.AA != o;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum4() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(Object o) {
                       //@ assume !(o instanceof Z) ;
                       //@ assert Z.AA != o;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum4a() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(Object o) {
                       //@ assume (o instanceof Z) ;
                       //@ assert o == Z.AA || o == Z.CC || o == Z.BB;
                    }
                }
                """
                );
    }
    
    @Test
    public void testUseEnum5() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 enum Z { AA, BB, CC }
                 public class TestJava {
                    public void m(Object o) {
                       //@ assert Z.AA != o;
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Assert) in method m",12
                );
    }
    
    @Test
    public void enumSwitch() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                    //@ ensures \\result > 0;
                    //@ ensures the_value == MyEnum.ONE ==> \\result == 2;
                    //@ ensures the_value == MyEnum.TWO ==> \\result == 4;
                    //@ ensures the_value == MyEnum.THREE ==> \\result == 8;
                    //@ ensures \\result == 2 || \\result == 4 || \\result == 8;
                    public int switchStatement(final MyEnum the_value) {
                      int result = 0;
                      switch (the_value) {
                        case ONE:
                          result = 2;
                          break;

                        case TWO:
                          result = 4;
                          break;

                        case THREE:
                          result = 8;
                          break;

                        default:
                          //@ unreachable;
                          result = 1;
                      }
                      return result;
                   }

                   static public enum MyEnum {
                      ONE, TWO, THREE;
                   }
                }
                """
                );
        }

    // An enum with constant bodies is implicitly sealed: its values belong only to it or to the classes
    // of those bodies, so not to an interface that none of these implements (#1264)
    @Test
    public void gitbug1264_sealed() {
        helpEsc("tt.TestJava",
                """
                package tt;
                interface I {}
                interface J {}
                enum Some { AA { }, BB }
                enum All { AA { }, BB { } }
                enum WithJ implements J { AA { }, BB }
                public class TestJava {
                    public void some(Some e) {
                       Object o = e;
                       //@ assert !(o instanceof I);
                       //@ assert false; // axioms are consistent
                    }
                    public void all(All e) {
                       Object o = e;
                       //@ assert !(o instanceof I);
                       //@ assert false; // axioms are consistent
                    }
                    public void withJ(WithJ e) {
                       Object o = e;
                       //@ assert !(o instanceof I);
                       //@ assert o instanceof J;
                       //@ assert false; // axioms are consistent
                    }
                }
                """
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method some",12
                ,"/tt/TestJava.java:16: verify: The prover cannot establish an assertion (Assert) in method all",12
                ,"/tt/TestJava.java:22: verify: The prover cannot establish an assertion (Assert) in method withJ",12
                );
    }

    // The dynamic type of a constant is the class of its body, or the enum if it has none (#1264)
    @Test
    public void gitbug1264_constantTypes() {
        helpEsc("tt.TestJava",
                """
                package tt;
                enum Some { AA { }, BB, CC }
                enum All { AA { }, BB { } }
                public class TestJava {
                    public void constants() {
                       //@ assert \\typeof(Some.AA) != \\type(Some);
                       //@ assert \\typeof(Some.BB) == \\type(Some);
                       //@ assert \\typeof(Some.BB) == \\typeof(Some.CC);
                       //@ assert Some.AA.getClass() != Some.BB.getClass();
                       //@ assert false; // axioms are consistent
                    }
                    public void all(All a, All b) {
                       //@ assert \\typeof(a) != \\type(All);
                       //@ assert a != b ==> \\typeof(a) != \\typeof(b);
                       //@ assert false; // axioms are consistent
                    }
                    public void some(Some a) {
                       //@ assert \\typeof(a) == \\type(Some); // not for AA
                    }
                }
                """
                ,"/tt/TestJava.java:10: verify: The prover cannot establish an assertion (Assert) in method constants",12
                ,"/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Assert) in method all",12
                ,"/tt/TestJava.java:18: verify: The prover cannot establish an assertion (Assert) in method some",12
                );
    }

    // The same facts within the enum itself, and for an enum permitted by a sealed interface (#1264)
    @Test
    public void gitbug1264_within() {
        helpEsc("tt.TestJava",
                """
                package tt;
                sealed interface S permits E, R {}
                record R(int x) implements S {}
                enum E implements S { AA { }, BB { };
                    void m() {
                       //@ assert \\typeof(this) != \\type(E);
                       //@ assert false; // axioms are consistent
                    }
                }
                public class TestJava {
                    public void m(S s) {
                       //@ assert s instanceof R || s == E.AA || s == E.BB;
                       //@ assert false; // axioms are consistent
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Assert) in method m",12
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",12
                );
    }
}
