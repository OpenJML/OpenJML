package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Test;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class statements extends TCBase {

    @Test public void testFor() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_invariant i>=0; decreasing -i; \n for (int i=0; i<10; i++) {}  \n}}"
                );
    }

    @Test public void testForWithModifies() {
        helpTCText("A.java"," class A { int k; void m() { \n //@  loop_modifies k; loop_invariant i>=0; decreasing -i;\n for (int i=0; i<10; i++) {}  \n}}"
                );
    }

    @Test public void testForWithModifies2() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_modifies x; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: cannot find symbol\n  symbol:   variable x\n  location: class A",20
                );
    }

    @Test public void testForWithModifies2a() {
        helpTCText("A.java"," class A { int j; void m() { \n //@ loop_modifies j; \n for (int i=0; i<10; i++) {}  \n}}"
                );
    }

    @Test public void testForWithModifies3() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_modifies \\nothing; \n for (int i=0; i<10; i++) {}  \n}}"
                );
    }

    @Test public void testForWithModifies4() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_modifies \\everything; \n for (int i=0; i<10; i++) {}  \n}}"
                );
    }

    @Test public void testForWithModifies5() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_modifies ; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: Use \\nothing to denote an empty list of locations in an assignable clause",20
                );
    }

    @Test public void testForWithModifies6() {
        helpTCText("A.java"," class A { int k; void m() { \n //@ loop_modifies k[; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: illegal start of expression",22
                ,"/A.java:2: error: An invalid expression or succeeding token near here",24
                );
    }

    @Test public void testForWithModifies6a() {
        helpTCText("A.java"," class A { int k; void m() { \n //@ loop_modifies k.; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: Expected an identifier or star after the dot",22
                );
    }

    @Test public void testForWithModifies7() {
        helpTCText("A.java"," class A { int k; void m() { \n //@ loop_modifies k k k; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: Missing comma or otherwise ill-formed type name",22
                );
    }

    @Test public void testForWithModifies8() {
        helpTCText("A.java"," class A { int k; void m() { \n //@ loop_modifies k,,; \n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: Incorrectly formed or terminated store-reference near here",22
                ,"/A.java:2: error: Incorrectly formed or terminated store-reference near here",23
                );
    }

    @Test public void testForEach() {
        helpTCText("A.java"," class A { void m(java.util.List list) { \n //@ loop_invariant o != null; decreasing 6; \n for (Object o: list) {}  \n}}"
                );
    }

    @Test public void testWhile() {
        helpTCText("A.java"," class A { void m() { int i = 0; \n //@ loop_invariant i>=0; decreasing i; \n while (i>=0) {}  \n}}"
                );
    }

    @Test public void testFor2() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_invariant j;\n for (int i=0; i<10; i++) {}  \n}}"
                ,"/A.java:2: error: cannot find symbol\n  symbol:   variable j\n  location: class A",21
                );
    }

    @Test public void testLoop() {
        helpTCText("A.java"," class A { void m() { \n //@ loop_invariant j;\n int a = 0;  \n}}"
                ,"/A.java:3: error: variable declaration not allowed here",6
                ,"/A.java:2: error: Loop specifications must immediately precede a loop statement",6
                );
    }

    @Test public void testLoop2() {
        helpTCText("A.java"," class A { boolean j; void m() { \n //@ loop_invariant j;\n  \n}}"
                ,"/A.java:4: error: illegal start of statement",1
                ,"/A.java:2: error: Loop specifications must immediately precede a loop statement",6
                );
    }
    
    @Test public void testLoop3() {
        helpTCText("A.java"," class A { boolean j; void m() { \n //@ loop_invariant j;\n j=true; \n}}"
                ,"/A.java:2: error: Loop specifications must immediately precede a loop statement",6
                );
    }
    
    @Test public void testAssert() {
        helpTCText("A.java"," class A { Object o; void m() { \n /*@ assume true; assert o==o;*/\n  \n}}"
                );
    }

    @Test public void testAssert1() {
        helpTCText("A.java"," class A { Object o; void m() { \n //@ assume true: \"a\"; \n//@ assert false: \"b\";\n  \n}}"
                );
    }

    @Test public void testAssert2() {
        helpTCText("A.java"," class A { Object o; void m() { \n /*@ assume 0; assert o;*/\n  \n}}"
                ,"/A.java:2: error: incompatible types: int cannot be converted to boolean",13
                ,"/A.java:2: error: incompatible types: java.lang.Object cannot be converted to boolean",23
                );
    }

    @Test public void testAssert3() {
        helpTCText("A.java"," class A { Object o; void m() { \n /*@ assume ; assert ;*/\n  \n}}"
                ,"/A.java:2: error: illegal start of expression",13
                );
    }

    @Test public void testAssert4() {
        helpTCText("A.java"," class A { Object o; void m() { \n /*@ assume true assert false;*/\n  \n}}"
                ,"/A.java:2: error: Incorrectly formed or terminated assume statement near here -- perhaps a missing semicolon",17
                );
    }

    @Test public void testUnreachable() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ unreachable; \n i = 0; \n}}"
                );
    }

    @Test public void testUnreachable1() {
        expectedExit = 0;
        addOptions("--lang=jml");
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ unreachable \n i = 0; \n}}"
                //,"/A.java:2: warning: Inserting missing semicolon at the end of a unreachable statement",16
                );
    }

    @Test public void testSet() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ ghost int j; set j = 1; \n i = 0; \n}}"
                );
    }

    @Test public void testSet1() {
        expectedExit = 1;
        helpTCText("A.java"," class A { void m() { int i; \n //@ ghost int j; set j = 1 \n i = 0; \n}}"
                ,"/A.java:2: error: ';' expected",28
                );
    }
    
    @Test public void testSet1a() {
        expectedExit = 1;
        helpTCText("A.java"," class A { void m() { int i; \n //@ ghost int j; set j = 1 \n; i = 0; \n}}"
                ,"/A.java:2: error: ';' expected",28
                );
    }
    
    @Test public void testSet2() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ ghost int j; set if (true) {}; \n i = 0; \n}}"
                //,"/A.java:2: A set or debug statement may only contain assignments or method calls",23
                );
    }
    
    @Test public void testSet3() {
        helpTCText("A.java"," class A { boolean o; void m() { int i; \n //@ ghost boolean j; set j =  (o <==> \\old(o)); \n i = 0; \n}}"
                );
    }

    @Test public void testDecl() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ ghost int j; final ghost int k = 0; \n i = 0; \n}}"
                );
    }

    @Test public void testDec2() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ ghost int j; ghost final int k = 0; \n i = 0; \n}}"
                );
    }

    @Test public void testSpecs1() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ refining ensures i ==0; \n i = 0; \n}}"
                );
    }

    @Test public void testSpecs2() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ refining normal_behavior ensures i ==0; also behavior ensures i >= 0; \n i = 0; \n}}"
                );
    }

    @Test public void testSpecs3() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ refining also ensures i ==0; \n i = 0; \n}}"
                ,"/A.java:2: error: An also token may not follow a refining token",15
                );
    }

    @Test public void testSpecs4() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ refining public behavior ensures i ==0; \n i = 0; \n}}"
                ,"/A.java:2: error: No modifiers are allowed in the body of a refining statement",15
                );
    }

    @Test public void testSpecs5() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n //@ refining ensures i ==0; \n //@ assert true; \n i = 0; \n}}"
                ,"/A.java:3: error: Statement specs may not precede a JML statement clause",6
                );
    }

    @Test public void testSpecs6() {
        helpTCText("A.java"," class A { Object o; void m() { int i = 0; \n //@ refining ensures true; \n //@ loop_invariant true; \n while (i < 0) {} \n}}"
                );
    }

    @Test public void testSynchronized1() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n synchronized (this) { i = 0; } \n}}"
                );
    }

    @Test public void testSynchronized2() {
        helpTCText("A.java"," class A { Object o; void m() { int i; \n synchronized (this) { i = 0; } \n}}"
                );
    }

    @Test public void testSynchronized3() {
        helpTCText("A.java"," class A { Object o; synchronized void m() { int i; \n  { i = 0; } \n}}"
                );
    }

    @Test public void testSynchronized() {
        helpTCText("A.java"," public class A { void m() { \n synchronized (this) { ; } \n}}"
                );
    }

    @Test public void testSynchronized4() { // Bug 3316767
        helpTCText("A.java"," public class A { void m() { \n synchronized (this) {  } \n}}"
                );
    }

    @Test public void testEmptyBlock() { // Bug 3316853
        helpTCText("A.java"," public class A { void m() { { } }  { { } } static { { } }  }"
                );
    }


    // A ghost declaration initialized with a JML expression in an if branch crashed javac's preFlow (#1052)
    @Test public void testGhostOldInIf() {
        helpTCText("A.java"," public class A { int x; void m(boolean b) { \n if (b) { //@ ghost int y = \\old(x); \n } \n}}"
                );
    }

    @Test public void testGhostOldInIfErr() {
        helpTCText("A.java"," public class A { int x; void m(boolean b) { \n if (b) { //@ ghost int y = \\old(this.z); \n } \n}}"
                ,"/A.java:2: error: cannot find symbol\n  symbol: variable z",38
                );
    }

    @Test public void testGhostOldInSwitch() {
        helpTCText("A.java"," public class A { int x; void m(int k) { \n switch (k) { case 0: //@ ghost int y = \\old(x); \n break; } \n}}"
                );
    }

    @Test public void testGhostOldInLoopWithBinding() {
        helpTCText("A.java"," public class A { int x; void m(Object o) { \n while (!(o instanceof String s)) { //@ ghost int y = \\old(x); \n o = \"\"; } \n}}"
                );
    }

    // choose and repeat statements (#868)

    // With no else, a choose aborts when no guard holds, so g is definitely assigned after it
    @Test public void testChoose() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g;
                  //@ choose { i < 0 -> set g = -1; or i > 0 -> { ghost int k = 1; set g = k; } or -> set g = 0; }
                  //@ ghost int h = g;
                }}
                """
                );
    }

    @Test public void testChooseElse() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g;
                  //@ choose { i < 0 -> set g = -1; else set g = 0; }
                  //@ ghost int h = g;
                }}
                """
                );
    }

    @Test public void testChooseNotAssigned() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g;
                  //@ choose { i < 0 -> set g = -1; or i > 0 -> {} }
                  //@ ghost int h = g;
                }}
                """
                ,"/A.java:4: error: variable g might not have been initialized",21
                );
    }

    @Test public void testChooseGuardType() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g;
                  //@ choose { i -> set g = -1; }
                }}
                """
                ,"/A.java:3: error: incompatible types: int cannot be converted to boolean",16
                );
    }

    // Guards must be spec_pure: a non-spec_pure call is an error, not the usual warning
    @Test public void testChooseGuardEffects() {
        helpTCText("A.java", """
                public class A { //@ ghost int g;
                  int n() { return 0; }
                  void m(int i) {
                  //@ choose { (g = i) > 0 -> {} or n() > 0 -> {} }
                }}
                """
                ,"/A.java:4: error: Assignments are not allowed where pure expressions are expected",19
                ,"/A.java:4: error: A non-spec_pure method is being called where it is not permitted: A.n()",38
                );
    }

    // A guard ending in an identifier is not the start of a lambda
    @Test public void testChooseIdentGuard() {
        helpTCText("A.java", """
                public class A { void m(boolean b, int i, int j) {
                  //@ ghost int g;
                  //@ choose { b -> set g = 1; or i > j -> set g = 2; or (b) -> set g = 3; }
                  //@ repeat { b && i > j -> set g = 4; }
                }}
                """
                );
    }

    @Test public void testChooseScope() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ choose { i < 0 -> { ghost int k = 1; } or -> { ghost int j = k; } }
                  //@ ghost int h = k;
                }}
                """
                ,"/A.java:2: error: cannot find symbol\n  symbol:   variable k\n  location: class A",68
                ,"/A.java:3: error: cannot find symbol\n  symbol:   variable k\n  location: class A",21
                );
    }

    // choose and repeat are ghost statements: their effects must be on ghost memory; calls of non-pure methods are
    // allowed with a warning until their effects can be checked (#1183)
    @Test public void testChooseNonGhostEffects() {
        helpTCText("A.java", """
                public class A { int f; //@ ghost int gf;
                  void n() {}
                  //@ pure
                  int p() { return 0; }
                  void m(int i) {
                  int j = 0;
                  //@ choose { i < 0 -> j = 1; or i > 0 -> this.f += 1; or -> j++; }
                  //@ choose { i < 0 -> n(); or -> gf = p(); }
                  //@ choose { i < 0 -> set j = 1; }
                }}
                """
                ,"/A.java:7: error: Only ghost variables may be assigned in a choose statement",25
                ,"/A.java:7: error: Only ghost variables may be assigned in a choose statement",48
                ,"/A.java:7: error: Only ghost variables may be assigned in a choose statement",63
                ,"/A.java:8: warning: Not yet implemented: checking that a non-pure method called in a choose statement has only ghost side effects: A.n()",26
                ,"/A.java:9: error: The LHS in a set statement must be a ghost variable",29
                );
    }

    @Test public void testChooseReturnThrow() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ choose { i < 0 -> return; or -> throw new RuntimeException(); }
                }}
                """
                ,"/A.java:2: error: A return statement is not allowed in a choose statement",25
                ,"/A.java:2: error: A throw statement is not allowed in a choose statement",39
                );
    }

    @Test public void testRepeat() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g = i;
                  //@ repeat { g > 10 -> set g = g - 1; or g < 0 -> { set g = g + 1; if (g == -5) break; } or g == 5 -> continue; }
                  //@ ghost int h = g;
                }}
                """
                );
    }

    // A ghost variable assigned only in a repeat body is not definitely assigned after it
    @Test public void testRepeatNotAssigned() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g;
                  //@ repeat { i > 0 -> { set g = 1; break; } }
                  //@ ghost int h = g;
                }}
                """
                ,"/A.java:4: error: variable g might not have been initialized",21
                );
    }

    @Test public void testRepeatUnreachable() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g = 0;
                  //@ repeat { i > 0 -> { choose { i > 1 -> break; or -> continue; } set g = 1; } }
                }}
                """
                ,"/A.java:3: error: unreachable statement",70
                );
    }

    // break and continue may not leave a choose or repeat statement, except to end or repeat a repeat
    @Test public void testChooseJumps() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g = 0;
                  lbl: while (i > 0) {
                    //@ choose { i > 1 -> break; or -> continue; }
                    //@ repeat { i > 1 -> break lbl; or i > 2 -> { while (g < 1) { set g = g + 1; break; } } }
                    i--;
                  }
                }}
                """
                ,"/A.java:4: error: A break or continue statement may not exit a choose statement",27
                ,"/A.java:4: error: A break or continue statement may not exit a choose statement",40
                ,"/A.java:5: error: A break or continue statement may not exit a repeat statement",27
                );
    }

    // A repeat takes loop specifications, as a while loop does
    @Test public void testRepeatLoopSpecs() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g = i;
                  //@ loop_invariant g >= 0 && \\old(g, LoopInit) >= g;
                  //@ loop_decreases g;
                  //@ loop_modifies g;
                  //@ repeat { g > 0 -> set g = g - 1; }
                  //@ loop_invariant h >= 0;
                  //@ repeat { g > 0 -> set g = g - 1; }
                }}
                """
                ,"/A.java:7: error: cannot find symbol\n  symbol:   variable h\n  location: class A",22
                );
    }

    @Test public void testChooseLoopSpecs() {
        helpTCText("A.java", """
                public class A { void m(int i) {
                  //@ ghost int g = i;
                  //@ loop_invariant g >= 0;
                  //@ choose { g > 0 -> set g = g - 1; }
                }}
                """
                ,"/A.java:3: error: Loop specifications must immediately precede a loop statement",7
                );
    }

// TODO - need tests for hence_by; test for local specification cases; tests for pure methods in expressions
}
