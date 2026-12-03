package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.openjml.runners.ParameterizedWithNames;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfunction extends EscBase {

    @Override
    public void setUp() throws Exception {
        //noCollectDiagnostics = true;
        super.setUp();
        addOptions("--nullable-by-default"); // Because the tests were written this way
        //addOptions("-trace");
        //JmlEsc.escdebug = true;
        //org.jmlspecs.openjml.provers.YicesProver.showCommunication = 3;
        //print = true;
    }
 
    
    
    @Test
    public void testMethodAxioms() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 //@ code_java_math spec_java_math
                public class TestJava  {
                  //@ normal_behavior
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ pure
                  //@ model public boolean m(int i);
                  @org.jmlspecs.annotation.Options("--z3=mbqi") public void mm() {
                  //@ assert (\\forall int k; 3<k && k <7; m(k));
                  //@ assert (\\forall int k; 3<k && k <7; m(k-1));
                  //@ assert !(\\forall int k; -3<k && k <7; m(k));
                  }
                }
                """
                );
    }

    
    @Test
    public void testMethodAxioms2() {
        helpEsc("tt.TestJava",
                """
                package tt;
                 //@ code_java_math spec_java_math
                public class TestJava  {
                  //@ normal_behavior
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ pure
                  //@ model public boolean m(int i);
                  //@ pure
                  @org.jmlspecs.annotation.Options("--z3=mbqi") public void mm() {
                  //@ assert !(\\forall int k; 3<k && k <11; m(k));
                  }
                }
                """
                );
    }

    /** The SMT text for a method is the same in two compilations in one JVM, where identity hash codes
     *  differ; symbol order that depended on them made testMethodAxioms2 intermittent. */
    @Test
    public void testDeterministicSmt() throws Exception {
        java.io.File smt = java.io.File.createTempFile("escfunction", ".smt2");
        smt.deleteOnExit();
        main.addOptions("--smt=" + smt.getPath());
        String source = """
                package tt;
                 //@ code_java_math spec_java_math
                public class TestJava  {
                  //@ normal_behavior
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ pure
                  //@ model public boolean m(int i);
                  //@ pure
                  public void mm() {
                  //@ assert m(5);
                  }
                }
                """;
        helpEsc("tt.TestJava", source);
        String first = java.nio.file.Files.readString(smt.toPath());
        tearDown(); setUp(); // a fresh compiler, in the same JVM
        main.addOptions("--smt=" + smt.getPath());
        helpEsc("tt.TestJava", source);
        String second = java.nio.file.Files.readString(smt.toPath());
        Assert.assertFalse("No SMT written", first.isEmpty());
        Assert.assertEquals("SMT differs between compilations", first, second);
    }

    /** The SMT text for a method does not depend on the methods translated before it in its class
     *  (heap-state numbering restarts for each outermost method), even when an earlier method
     *  contains an anonymous class, whose methods are translated within it. */
    @Test
    public void testSmtIndependentOfMethodOrder() throws Exception {
        java.nio.file.Path all = java.nio.file.Files.createTempDirectory("escfunctionAll");
        java.nio.file.Path one = java.nio.file.Files.createTempDirectory("escfunctionOne");
        String source = """
                package tt;
                /*@ code_java_math spec_java_math */ public class TestJava  {
                  public int f;
                  //@ assignable f;
                  //@ ensures f == \\old(f) + 1;
                  public void inc() { f++; }
                  public void m1() {
                    inc(); inc();
                    Runnable r = new Runnable() { public void run() { inc(); } };
                    inc();
                  }
                  //@ ensures f == \\old(f) + 1;
                  public void m2() {
                    inc();
                  }
                }
                """;
        main.addOptions("--smt=" + all + "/%_.smt2");
        helpEsc("tt.TestJava", source);
        tearDown(); setUp(); // a fresh compiler, verifying only m2
        main.addOptions("--smt=" + one + "/%_.smt2", "--method=m2");
        helpEsc("tt.TestJava", source);
        // Temporary names differ between the two runs, so compare the heap variables and heap values only
        Assert.assertEquals("Heap terms for m2 differ when other methods precede it",
                heapTerms(one.resolve("m2.smt2")), heapTerms(all.resolve("m2.smt2")));
    }

    /** The heap variables and the heap-value constants in an SMT file, in order */
    private static java.util.List<String> heapTerms(java.nio.file.Path smt) throws java.io.IOException {
        var terms = new java.util.ArrayList<String>();
        var m = java.util.regex.Pattern.compile("\\|[^|]*heap[^|]*\\|( \\d+\\))?").matcher(java.nio.file.Files.readString(smt));
        while (m.find()) terms.add(m.group());
        Assert.assertFalse("No heap terms in " + smt, terms.isEmpty());
        return terms;
    }

    @Test
    public void testFunction() {
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.* ;
                public @Immutable class TestJava  {
                  //@ normal_behavior
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ @NoState
                  //@ model public boolean mfunc(int i);
                  int n;
                  public void mm() {
                  //@ assert mfunc(5);
                  //@ assert !mfunc(0);
                  }
                }
                """
                );
    }

    @Test
    public void testFunctionError3() {
        expectedExit = 1;
        addOptions("-check");
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.* ;
                public class TestJava  {
                  //@ normal_behavior
                  //@ assignable n;
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ @NoState
                  //@ model public boolean mfunc(int i);
                  int n;
                  public void mm() {
                  //@ assert mfunc(5);
                  //@ assert !mfunc(0);
                  }
                }
                """
                //,"/tt/TestJava.java:6: error: A non-static function method must be a member of a Immutable class", 7 // FIXME
                ,"/tt/TestJava.java:4: error: A no_state method may not read class fields: n", 18
                ,"/tt/TestJava.java:4: error: no_state methods are implicitly pure and may not assign to any fields: n",18
                );
    }

    @Test
    public void testFunctionError2() {
    	expectedExit = 1;
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.* ;
                public @Immutable class TestJava  {
                  //@ normal_behavior
                  //@ assignable n;
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ @NoState
                  //@ model public boolean mfunc(int i);
                  int n;
                  public void mm() {
                  //@ assert mfunc(5);
                  //@ assert !mfunc(0);
                  }
                }
                """
                ,"/tt/TestJava.java:4: error: A no_state method may not read class fields: n", 18
                ,"/tt/TestJava.java:4: error: no_state methods are implicitly pure and may not assign to any fields: n",18
                );
    }

    @Test
    public void testFunctionError() {
    	expectedExit = 1;
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.* ;
                public @Immutable class TestJava  {
                  //@ normal_behavior
                  //@ assignable n;
                  //@ ensures \\result == (i > 0 && i < 10);

                  //@ model no_state public boolean mfunc(int i);
                  int n;
                  public void mm() {
                  //@ assert mfunc(5);
                  n = 0;
                  //@ assert !mfunc(n);
                  }
                }
                """
                ,"/tt/TestJava.java:4: error: A no_state method may not read class fields: n", 18
                ,"/tt/TestJava.java:4: error: no_state methods are implicitly pure and may not assign to any fields: n",18
                );
    }

    
    @Test
    public void testStaticFunction() {
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.* ;
                public class TestJava  {
                  //@ normal_behavior
                  //@ ensures \\result == (i > 0 && i < 10);
                  //@ @NoState
                  //@ static model public boolean mfunc(int i);
                  int n;
                  public void mm() {
                  //@ assert mfunc(5);
                  n = 0;
                  //@ assert !mfunc(n);
                  }
                }
                """
                );
    }
}

