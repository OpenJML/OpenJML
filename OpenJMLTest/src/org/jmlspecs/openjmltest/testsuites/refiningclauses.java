package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Test;

/** Parsing and type-checking of returns, throws, breaks and continues clauses in refining specifications (#867). */
public class refiningclauses extends TCBase {

    @Test public void testValid() {
        helpTCText("A.java",
                """
                public class A {
                  int m(int[] a) {
                    outer: for (int x: a) {
                      inner: while (x > 0) {
                        //@ refining
                        //@   returns \\result > 0;
                        //@   throws \\exception instanceof RuntimeException;
                        //@   breaks x > 0;
                        //@   breaks outer: true;
                        //@   continues;
                        //@   continues outer: x < 0;
                        { if (x > 5) return x; x--; }
                      }
                    }
                    return 0;
                  }
                }
                """
                );
    }

    @Test public void testAbsentExpressions() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    while (true) {
                      //@ refining
                      //@   returns;
                      //@   throws;
                      //@   breaks;
                      //@   continues;
                      { if (i > 5) return; }
                    }
                  }
                }
                """
                );
    }

    @Test public void testThrowsForms() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    //@ refining
                    //@   throws (RuntimeException e) e != null;
                    { }
                    //@ refining
                    //@   signals \\exception != null;
                    { }
                    //@ refining
                    //@   signals (RuntimeException) true;
                    { }
                  }
                  //@ throws \\exception != null;
                  //@ throws;
                  void n() {}
                }
                """
                );
    }

    @Test public void testResultInVoid() {
        helpTCText("A.java",
                """
                public class A {
                  void m() {
                    //@ refining
                    //@   returns \\result == 0;
                    { }
                  }
                }
                """
                ,"/A.java:4: error: A \\result expression may not be used in the specification of a method that returns void", 20
                );
    }

    @Test public void testResultElsewhere() {
        helpTCText("A.java",
                """
                public class A {
                  int m() {
                    //@ refining
                    //@   ensures \\result == 0;
                    //@   throws \\result == 0;
                    { }
                    //@ refining
                    //@   signals \\result == 0;
                    { }
                    return 0;
                  }
                }
                """
                ,"/A.java:4: error: A \\result expression may not be in a ensures clause in a statement specification", 20
                ,"/A.java:5: error: A \\result expression may not be in a throws clause", 19
                ,"/A.java:8: error: A \\result expression may not be in a signals clause", 20
                );
    }

    @Test public void testNoBreakTarget() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    //@ refining
                    //@   breaks;
                    //@   continues;
                    { }
                    switch (i) {
                      case 0:
                        //@ refining
                        //@   breaks;
                        //@   continues;
                        { }
                    }
                  }
                }
                """
                ,"/A.java:4: error: A breaks clause without a label must be inside a loop or switch statement", 11
                ,"/A.java:5: error: A continues clause without a label must be inside a loop", 11
                ,"/A.java:11: error: A continues clause without a label must be inside a loop", 15
                );
    }

    @Test public void testBadLabels() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    blk: {
                      while (i > 0) {
                        //@ refining
                        //@   breaks blk: true;
                        //@   breaks nope: true;
                        //@   continues blk: true;
                        //@   continues nope: true;
                        { i--; }
                      }
                    }
                  }
                }
                """
                ,"/A.java:7: error: undefined label: nope", 22
                ,"/A.java:8: error: not a loop label: blk", 25
                ,"/A.java:9: error: undefined label: nope", 25
                );
    }

    @Test public void testDuplicates() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    lp: while (i > 0) {
                      //@ refining
                      //@   returns true;
                      //@   returns false;
                      //@   throws true;
                      //@   signals (RuntimeException e) true;
                      //@   breaks true;
                      //@   breaks lp: false;
                      //@   continues;
                      //@   continues lp: true;
                      { i--; }
                    }
                  }
                }
                """
                ,"/A.java:6: error: A refining specification case may have at most one returns clause", 13
                ,"/A.java:8: error: A refining specification case may have at most one signals clause", 13
                ,"/A.java:10: error: A refining specification case may have at most one breaks clause for each target", 13
                ,"/A.java:12: error: A refining specification case may have at most one continues clause for each target", 13
                );
    }

    @Test public void testDuplicatesNested() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    //@ refining
                    //@   returns true;
                    //@   {| requires i > 0; returns false; also requires i <= 0; |}
                    { }
                  }
                }
                """
                ,"/A.java:5: error: A refining specification case may have at most one returns clause", 30
                );
    }

    @Test public void testDistinctTargets() {
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    a: while (i > 0) {
                      b: while (i > 1) {
                        //@ refining
                        //@   breaks a: true;
                        //@   breaks b: true;
                        //@   breaks c: true;
                        c: { i--; }
                      }
                    }
                  }
                }
                """
                ,"/A.java:8: error: undefined label: c", 22
                );
    }

    @Test public void testYield() {
        // A yield leaving the refining statement is an error; one inside it, to an inner switch expression, is not
        helpTCText("A.java",
                """
                public class A {
                  int m(int i) {
                    int r = switch (i) {
                      case 0 -> {
                        //@ refining
                        //@   ensures true;
                        { yield 1; }
                      }
                      case 1 -> {
                        int k;
                        //@ refining
                        //@   ensures true;
                        { k = switch (i) { case 1 -> { yield 2; } default -> 3; }; }
                        yield k;
                      }
                      default -> 0;
                    };
                    return r;
                  }
                }
                """
                ,"/A.java:7: error: A yield statement may not leave a refining statement", 11
                );
    }

    @Test public void testBehaviorKinds() {
        // normal_behavior: no abrupt exits; exceptional_behavior: only throws
        helpTCText("A.java",
                """
                public class A {
                  void m(int i) {
                    while (i > 0) {
                      //@ refining normal_behavior
                      //@   returns; throws; breaks; continues;
                      { i--; }
                      //@ refining exceptional_behavior
                      //@   returns; throws; breaks; continues;
                      { i--; }
                      //@ refining behavior
                      //@   returns; throws; breaks; continues;
                      { i--; }
                      //@ refining normal_behavior
                      //@   requires i > 0;
                      //@   {| requires i > 1; continues; also requires i == 1; |}
                      { i--; }
                    }
                  }
                }
                """
                ,"/A.java:5: error: A returns clause is not permitted in a normal_behavior specification case", 13
                ,"/A.java:5: error: A throws clause is not permitted in a normal_behavior specification case", 22
                ,"/A.java:5: error: A breaks clause is not permitted in a normal_behavior specification case", 30
                ,"/A.java:5: error: A continues clause is not permitted in a normal_behavior specification case", 38
                ,"/A.java:8: error: A returns clause is not permitted in a exceptional_behavior specification case", 13
                ,"/A.java:8: error: A breaks clause is not permitted in a exceptional_behavior specification case", 30
                ,"/A.java:8: error: A continues clause is not permitted in a exceptional_behavior specification case", 38
                ,"/A.java:15: error: A continues clause is not permitted in a normal_behavior specification case", 32
                );
    }

    @Test public void testNestedKeyword() {
        // a {| |} group nests clause sequences within the enclosing case: its alternatives have no
        // behavior keyword, modifiers or code token of their own
        helpTCText("A.java",
                """
                public class A {
                  //@ normal_behavior
                  //@   requires true;
                  //@   {| requires true; also behavior requires true; |}
                  void m(int i) {
                    while (i > 0) {
                      //@ refining
                      //@   {| normal_behavior requires i > 1; |}
                      { i--; }
                    }
                  }
                  //@ requires true;
                  //@ {| requires true; also public requires true; also code requires true; |}
                  void n() {}
                  //@ requires true;
                  //@ {| code requires true; also code normal_behavior requires true; |}
                  void p() {}
                }
                """
                ,"/A.java:4: error: A specification case nested within {| |} may not have a behavior keyword", 32
                ,"/A.java:8: error: A specification case nested within {| |} may not have a behavior keyword", 16
                ,"/A.java:13: error: A specification case nested within {| |} may not have modifiers", 30
                ,"/A.java:13: error: A specification case nested within {| |} may not have a code token", 57
                ,"/A.java:16: error: A specification case nested within {| |} may not have a code token", 10
                ,"/A.java:16: error: A specification case nested within {| |} may not have a code token", 35
                ,"/A.java:16: error: A specification case nested within {| |} may not have a behavior keyword", 40
                );
    }

    @Test public void testNoAbruptBehavior() {
        // abrupt_behavior is not a JML keyword
        helpTCText("A.java",
                """
                public class A {
                  //@ abrupt_behavior
                  //@   requires true;
                  void n() {}
                }
                """
                ,"/A.java:3: error: ';' expected", 17
                ,"/A.java:3: error: illegal start of type", 18
                ,"/A.java:3: error: <identifier> expected", 22
                );
    }

    @Test public void testMissingAlso() {
        // a specification case that follows another without 'also' is accepted, with a warning
        expectedExit = 0;
        helpTCText("A.java",
                """
                public class A {
                  //@ requires true;
                  //@ normal_behavior {| requires true; |}
                  void m(int i) {
                    while (i > 0) {
                      //@ refining
                      //@   requires i > 1;
                      //@   behavior continues;
                      { i--; }
                    }
                  }
                }
                """
                ,"/A.java:3: warning: A specification case following another should begin with 'also'", 7
                ,"/A.java:8: warning: A specification case following another should begin with 'also'", 13
                );
    }

    @Test public void testNotInRefining() {
        helpTCText("A.java",
                """
                public class A {
                  //@ returns true;
                  //@ breaks true;
                  //@ continues true;
                  void m() {}
                }
                """
                ,"/A.java:2: error: A returns clause may only be in a refining specification", 7
                ,"/A.java:3: error: A breaks clause may only be in a refining specification", 7
                ,"/A.java:4: error: A continues clause may only be in a refining specification", 7
                );
    }
}
