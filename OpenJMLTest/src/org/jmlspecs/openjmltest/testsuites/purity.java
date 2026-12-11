package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.*;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class purity extends TCBase {

    @Override
    public void setUp() throws Exception {
//        noCollectDiagnostics = true;
//        jmldebug = true;
        super.setUp();
        addOptions("--no-require-white-space");
    }

    /** Test scanning something very simple */
    @Test
    public void testPure() {
        helpTCText(null, " class A { /*@ pure */ boolean m() { return true; }  \n //@ invariant m(); \n}"
                );
    }

    /** Test scanning something very simple */
    @Test
    public void testSpecPure() {
        helpTCText(null, " class A { /*@ spec_pure */ boolean m() { return true; }  \n //@ invariant m(); \n}"
                );
    }

    /** Test scanning something very simple */
    @Test
    public void testAllocate() {
        helpTCText(null, " class A { /*@ strictly_pure */ boolean m() { return new Object() != null; }  \n /*@ spec_pure */ boolean q() { return new Object() != null; } \n}"
                ,"/TEST.java:1: error: Object allocations are not permitted in strictly_pure methods", 54
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:1:", 16
                );
    }

    @Test
    public void testAllocateArray() {
        helpTCText(null, " class A { /*@ strictly_pure */ boolean m() { return new int[2] != null; }  \n /*@ spec_pure */ boolean q() { return new int[2] != null; } \n}"
                ,"/TEST.java:1: error: Array allocations are not permitted in strictly_pure methods", 54
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:1:", 16
                );
    }

    /** Test scanning something very simple */
    @Test
    public void testStrictlyPure() {
        helpTCText(null, " class A { /*@ strictly_pure */ boolean m() { return true; }  \n //@ invariant m(); \n}"
                );
    }

    @Test
    public void testCallPure() {
        helpTCText(null, " class A { /*@ strictly_pure */ int m() { return q(); }  \n /*@ spec_pure */ int q() { return m(); } \n}"
                ,"/TEST.java:1: error: strictly_pure methods may not call spec_pure methods: q()", 51
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:1:", 16
                );
    }

    /** Test scanning something very simple */
    @Test
    public void testPure2() {
        expectedExit = 0;
        helpTCText(null, " class A {  boolean m() { return true; }  \n //@ invariant m(); \n}"
               ,"/TEST.java:2: warning: A non-spec_pure method is being called where it is not permitted: A.m()",17
               );
    }
    
    @Test
    public void testSpecFile() {
        addMockFile("$A/A.jml","public class A { /*@pure*/ int m();  //@ invariant m() == 0; \n}");
        helpTCText("A.java","public class A {  int m() { return 0; }  \n }"
                );
        
    }

    @Test
    public void testSpecFile2() {
        expectedExit = 0;
        addMockFile("$A/A.jml","public class A {  int m();  //@ invariant m() == 0; \n}");
        helpTCText("A.java","public class A {  int m() { return 0; }  \n }"
                ,"/$A/A.jml:1: warning: A non-spec_pure method is being called where it is not permitted: A.m()",44
                );
        
    }
    
    @Test
    public void testSpecFile3() {
        expectedExit = 0;
        addMockFile("$A/A.jml","public class A {  /*@ pure */ int m();  //@ invariant m() == 0; \n}");
        helpTCText("A.java","public class A {  int m() { return 0; }  \n }"
                );
        
    }
    
    @Test
    public void testSpecFile3a() {
        expectedExit = 0;
        addMockFile("$A/A.jml","public class A {  int m();  //@ invariant m() == 0; \n}");
        helpTCText("A.java","public class A {  int m() { return 0; }  \n }"
                ,"/$A/A.jml:1: warning: A non-spec_pure method is being called where it is not permitted: A.m()",44
                );
        
    }
    
    @Test
    public void testPureAssign() {
        helpTCText(null, " class A {  boolean b,bb;  \n //@ invariant (b=bb); \n}"
                ,"/TEST.java:2: error: Assignments are not allowed where pure expressions are expected",18
                );
    }

    @Test
    public void testPureAssignOp() {
        helpTCText(null, " class A {  int b,bb;  \n //@ invariant (b+=bb)==0; \n}"
                ,"/TEST.java:2: error: Assignments are not allowed where pure expressions are expected",18
                );
    }

    @Test
    public void testModelMethodIncDec() {
        expectedExit = 6; // Doing an esc run so the assignable clause is checked
        addOptions("--esc", "--spec-math=java"); // FIXME - : `THIS.b should be a non-translated expression
        helpTCText(null, " class A {  int b;  \n //@ pure model boolean m() { return (b++)==(++b) && (b--) == (--b); } \n}"
                ,anyorder(
                seq("/TEST.java:2: verify: The prover cannot establish an assertion (Assignable: /TEST.java:2:) in method m: `THIS.b",46
                ,"/TEST.java:2: verify: Associated declaration: /TEST.java:2:",6
                )
                ,seq("/TEST.java:2: verify: The prover cannot establish an assertion (Assignable: /TEST.java:2:) in method m: `THIS.b",40
                ,"/TEST.java:2: verify: Associated declaration: /TEST.java:2:",6
                )
                )
                );
    }

    @Test
    public void testMethodIncDec() {
        expectedExit = 6; // Doing an esc run so the assignable clause is checked
        addOptions("--esc", "--code-math=java");
        helpTCText(null, " class A {  int b;  \n //@ pure \n boolean m() { return (b++)==(++b) && (b--) == (--b); } \n}"
                ,anyorder(
                seq("/TEST.java:3: verify: The prover cannot establish an assertion (Assignable: /TEST.java:2:) in method m: `THIS.b",31
                ,"/TEST.java:2: verify: Associated declaration: /TEST.java:3:",6
                )
                ,seq("/TEST.java:3: verify: The prover cannot establish an assertion (Assignable: /TEST.java:2:) in method m: `THIS.b",25
                ,"/TEST.java:2: verify: Associated declaration: /TEST.java:3:",6
                )
                )
                );
    }

    @Test
    public void testPureIncrement() {
        helpTCText(null, " class A {  int b;  \n //@ invariant 0==(++b); \n}"
                ,"/TEST.java:2: error: Increment and decrement operators are not allowed where pure expressions are expected",20
                );
    }

    @Test
    public void testPureIncrement2() {
        helpTCText(null, " class A {  int b,bb;  \n //@ invariant 0==(b++); \n}"
                ,"/TEST.java:2: error: Increment and decrement operators are not allowed where pure expressions are expected",21
                );
    }

    @Test
    public void testPureDecrement() {
        helpTCText(null, " class A {  int b,bb;  \n //@ invariant 0==(--b); \n}"
                ,"/TEST.java:2: error: Increment and decrement operators are not allowed where pure expressions are expected",20
                );
    }

    @Test
    public void testPureDecrement2() {
        helpTCText(null, " class A {  int b,bb;  \n //@ invariant 0==(b--); \n}"
                ,"/TEST.java:2: error: Increment and decrement operators are not allowed where pure expressions are expected",21
                );
    }

    @Test
    public void testPureArrayAllocation() {
        helpTCText(null, " class A {  /*@ strictly_pure */ void m() { var a = new int[5]; }}"
                ,"/TEST.java:1: error: Array allocations are not permitted in strictly_pure methods",53
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:1:",17
                );
    }

    @Test
    public void testPureObjectAllocation() {
        helpTCText(null, " class A {  /*@ strictly_pure */ void m() { var a = new Object(); }}"
                ,"/TEST.java:1: error: Object allocations are not permitted in strictly_pure methods",53
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:1:",17
                );
    }

    /** Test a method in a pure class */
    @Test
    public void testPureClass() {
        helpTCText(null, " class A extends B {  \n //@ invariant mm(); \n} /*@ pure */ class B { boolean mm() { return true; } }"
                );
    }

    /** Test that pure is inherited by method */
    @Test
    public void testPureClass2() {
        expectedExit = 0;
        helpTCText(null, " class A extends B { boolean mm() { return true; } \n //@ invariant mm(); \n} /*@ pure */ class B { boolean mm() { return true; } }"
                );
    }

    /** Test that pure is not inherited by class */
    @Test
    public void testPureClass2a() {
        expectedExit = 0;
        helpTCText(null, " class A extends B { boolean mm() { return true; } \n //@ invariant mm(); \n} /*@ pure */ class B {  }"
                ,"/TEST.java:2: warning: A non-spec_pure method is being called where it is not permitted: A.mm()",18
                );
    }

    /** Test that pure from enclosing class does apply */
    @Test
    public void testPureClass3() {
        helpTCText(null, " /*@ pure */ class A  {  static class B { //@ invariant mm(); \n boolean mm() { return true; } }\n } "
                );
    }

    @Test
    public void testCollection() {
        helpTCText(null, " class A { /*@ pure */ public int m(java.util.Vector v) { return v.size(); }\n } "
                );
    }

    @Test
    public void testCollection2() {
        helpTCText(null, " class A  {  public void m(java.util.Vector v) { //@ assert 0 == v.size(); \n }} "
                );
    }

    @Test
    public void testCollection3() {
        helpTCText(null, " class A  {  public void m(java.util.Vector v) { //@ assert 0 == v.size(); }\n } " // Intentional typo
                ,"/TEST.java:2: error: illegal start of type", 2
                ,"/TEST.java:2: error: reached end of file while parsing", 3
                );
    }

    @Test
    public void testPureNotSpecPureDefault() {
        expectedExit = 0;
        helpTCText(null, " class A { /*@ pure */ Object m() { return new Object(); }  \n //@ invariant m() != null; \n}"
                ,"/TEST.java:2: warning: A non-spec_pure method is being called where it is not permitted: A.m()", 17
                );
    }
    
    @Test
    public void testPureNotSpecPureForbid() {
        addOptions("--no-allow-pure-in-specs");
        expectedExit = 0;
        helpTCText(null, " class A { /*@ pure */ Object m() { return new Object(); }  \n //@ invariant m() != null; \n}"
                ,"/TEST.java:2: warning: A non-spec_pure method is being called where it is not permitted: A.m()", 17
                );
    }
    
    @Test
    public void testPureNotSpecPureAllow() {
        addOptions("--allow-pure-in-specs");
        expectedExit = 0;
        helpTCText(null, " class A { /*@ pure */ Object m() { return new Object(); }  \n //@ invariant m() != null; \n}"
                );
    }
    
    @Test
    public void testNoState() {
        expectedExit = 1;
        helpTCText(null,
            """
            class A {
                public static final int K = 0;;
                public static int k;
                public int j;
        
                //@ no_state
                public int z1( int a) {
                    boolean b = k == 0; // ERROR
                    b = j == 0; // ERROR
                    b = this == null; // OK - the receiver is final (#1300)
                    b = 0 == Integer.MAX_VALUE; // OK
                    b = 0 == m(); // ERROR
                    b = 0 == mm(); // ERROR
                    b = 0 == ns(); // OK
                    b = 0 == nss(); // ERROR
                    b = 0 == A.k; // ERROR
                    b = 0 == A.K; // OK
                    return a;
                }
        
                //@ spec_pure
                public int m() { return 0; }
                //@ strictly_pure
                public static int mm() { return 0; }
                //@ no_state
                public int ns() { return 0; }
                //@ spec_pure
                public static int nss() { return 0; }
            }
            """
                ,"/TEST.java:8: error: A no_state method may not read a non-final field: k", 21
                ,"/TEST.java:9: error: A no_state method may not read a non-final field: j", 13
                ,"/TEST.java:12: error: no_state methods may not call spec_pure methods: m()", 19
                ,"/TEST.java:6: error: Associated declaration: /TEST.java:12:", 9
                ,"/TEST.java:13: error: no_state methods may not call strictly_pure methods: mm()", 20
                ,"/TEST.java:6: error: Associated declaration: /TEST.java:13:", 9
                ,"/TEST.java:15: error: no_state methods may not call spec_pure methods: nss()", 21
                ,"/TEST.java:6: error: Associated declaration: /TEST.java:15:", 9
                ,"/TEST.java:16: error: A no_state method may not read a non-final field: A.k", 19
        );
    }

    // A no_state method may read final fields, through final references, and array lengths, but not
    // non-final fields or array elements; its reads clause names only final locations (#1300)
    @Test
    public void testNoStateFinals() {
        expectedExit = 1;
        helpTCText(null,
            """
            class A {
                static final int[] SA = {1};
                final int fv;
                int nf;
                final int[] fa;
                int[] na;
                final A next;
                A nnext;
                A() { fv = 0; fa = new int[1]; na = fa; next = null; }

                //@ no_state
                int z1(int[] p) {
                    int b = fv;          // OK
                    b = this.fv;         // OK
                    b = next.fv;         // OK
                    b = fa.length;       // OK
                    b = p.length;        // OK
                    b = SA.length;       // OK
                    boolean bb = this == null; // OK
                    b = na.length;       // ERROR
                    b = nnext.fv;        // ERROR
                    b = nf;              // ERROR
                    b = SA[0];           // ERROR
                    b = p[0];            // ERROR
                    return b;
                }

                //@ normal_behavior
                //@   reads \\nothing;
                //@ also normal_behavior
                //@   reads fv, SA, this.next;
                //@ also normal_behavior
                //@   reads nf;
                //@ also normal_behavior
                //@   reads \\everything;
                //@ also normal_behavior
                //@   reads this.*;
                //@ also normal_behavior
                //@   reads SA[*];
                //@ no_state
                int z2() { return 0; }
            }
            """
                ,"/TEST.java:20: error: A no_state method may not read a non-final field: na", 13
                ,"/TEST.java:21: error: A no_state method may not read a non-final field: nnext", 13
                ,"/TEST.java:22: error: A no_state method may not read a non-final field: nf", 13
                ,"/TEST.java:23: error: A no_state method may not read an array element: SA[0]", 15
                ,"/TEST.java:24: error: A no_state method may not read an array element: p[0]", 14
                ,"/TEST.java:33: error: A no_state method may not read a non-final field: nf", 17
                ,"/TEST.java:35: error: A no_state method reads only final locations; its reads clause may not contain \\everything", 17
                ,"/TEST.java:37: error: A no_state method reads only final locations; its reads clause may not contain this.*", 21
                ,"/TEST.java:39: error: A no_state method may not read an array element: SA[*]", 19
        );
    }

    @Test
    public void testPurityInherited1() {
        expectedExit = 1;
        helpTCText(null,
            """
            class A {
                public int j;
            
                //@ no_state
                public void m() {}
            }
            
            class B extends A {
            
               public void m() { j = 0; } // implicitly no_state
            
            }
            """
                ,"/TEST.java:10: error: A no_state method may not read a non-final field: j", 22
        );
    }

    @Test
    public void testPurityInherited2() {
        expectedExit = 1;
        helpTCText(null,
            """
            class A {
                public int j;
            
                //@ spec_pure
                public void m() {}
            }
            
            class B extends A {
            
                //@ pure
                public void m() { j = 0; } // must be at least the purity of A.m
            
            }
            """
                ,"/TEST.java:10: error: A method must be at least as pure as a method it overrides: pure vs. spec_pure", 9
                ,"/TEST.java:4: error: Associated declaration: /TEST.java:10:", 9
        );
    }

    @Test
    public void testPurityInherited3() {
        expectedExit = 1;
        helpTCText(null,
            """
            //@ spec_pure
            class A {
                public int j;
            
                public void m() {}
            }
            
            class B extends A {
            
                //@ pure
                public void m() { }
            
            }
            """
                ,"/TEST.java:10: error: A method must be at least as pure as a method it overrides: pure vs. spec_pure", 9
                ,"/TEST.java:1: error: Associated declaration: /TEST.java:10:", 5
        );
    }

    @Test
    public void testPurityInherited4() {
        expectedExit = 1;
        helpTCText(null,
            """
            //@ no_state
            class A {
                /*@ pure */ A(){}
                public int j;
                public int m() { return 0; }
            }
            
            //@ pure
            class B extends A {
            
                public int m() { return j; }  // is no_state
            
            }
            """
                ,"/TEST.java:8: warning: Method B.m() inherits purity no_state but has default purity pure from enclosing class; specify purity explicitly to avoid confusion", 5
                ,"/TEST.java:11: error: A no_state method may not read a non-final field: j", 29
            );
    }

    @Test
    public void testPurityInherited5() {
        expectedExit = 0;
        helpTCText(null,
            """
            //@ pure
            class A {
                public int j;
            
                public int m() { return 0; }
            }
            
            //@ no_state
            class B extends A {
                /*@ pure */ B(){}
                public int m() { return j; } // is pure
            
            }
            """
                ,"/TEST.java:8: warning: Method B.m() inherits purity pure but has default purity no_state from enclosing class; specify purity explicitly to avoid confusion", 5
        );
    }
}
