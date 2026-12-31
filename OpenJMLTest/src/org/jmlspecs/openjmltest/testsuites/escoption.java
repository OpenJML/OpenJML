package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjml.JmlOption;
import org.jmlspecs.openjml.JmlOptions;
import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escoption extends EscBase {

    @Override
    public void setUp() throws Exception {
        captureOutput = true;
        checkOutput = false;
        super.setUp();
        addOptions("--nullable-by-default"); // Because the tests were written this way
        addOptions("--normal");
        addOptions("--check-feasibility=none","--no-require-white-space");
    }
 
    @Test
    public void testOptionValueBoolean() {
        collectSystemOutput(false);
        JmlOptions options = JmlOptions.instance(main.context());
        Assert.assertEquals("A", "openjml",JmlOption.LANG.value(context));
        Assert.assertEquals("B", "openjml",JmlOption.LANG.value(context));
        Assert.assertEquals("C", "openjml",options.get("--lang"));
        Assert.assertEquals("D", "openjml",options.get("--lang"));
        options.put(JmlOption.LANG, "jml");
        Assert.assertEquals("E", "jml",JmlOption.LANG.value(context));
        options.put(JmlOption.LANG, "openjml");
        Assert.assertEquals("F", "openjml",JmlOption.LANG.value(context));
        main.addOptions("--lang=jml");
        Assert.assertEquals("G", "jml",JmlOption.LANG.value(context));
        main.addOptions("--lang=openjml");
        Assert.assertEquals("H", "openjml",JmlOption.LANG.value(context));
        options.put(JmlOption.LANG, "openjml");
        Assert.assertEquals("I", "openjml",JmlOption.LANG.value(context));
        String out = output();
        Assert.assertEquals("J", "",out);
        Assert.assertTrue(errorOutput().isEmpty());
    }

    // FIXME -- adjust JmlOption calls
    @Test
    public void testOptionValue() {
        collectSystemOutput(false);
        JmlOptions options = JmlOptions.instance(context);
        Assert.assertEquals(null, JmlOption.METHOD.value(main.context()));
        Assert.assertEquals(null, options.get("-method"));
        options.put(JmlOption.METHOD, "xxx");
        Assert.assertEquals("xxx",options.value(JmlOption.METHOD));
        options.put(JmlOption.METHOD, null);
        Assert.assertEquals(null, JmlOption.METHOD.value(main.context()));
        options.put(JmlOption.METHOD, "");
        Assert.assertEquals("", options.value(JmlOption.METHOD));
        String out = output();
        org.junit.Assert.assertEquals("",out);
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    /** A program verified with and without --pipeline (#1037) */
    void helpPipeline() {
        helpEsc("tt.TestJava",
                """
                package tt;
                public class TestJava {
                  //@ requires i > 0;
                  //@ ensures \\result > 0;
                  public static int ok(int i) { return i; }
                  //@ ensures \\result > 0;
                  public static int bad(int i) { return i; }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:6:) in method bad",34
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:7:",7
        );
    }

    @Test // explicit, since OPENJML_pipeline=false (make unittests-par-nopipeline) changes the default
    public void testPipeline() {
        addOptions("--pipeline");
        Assert.assertTrue(JmlOption.PIPELINE.isSet(context));
        helpPipeline();
    }

    @Test
    public void testNoPipeline() {
        addOptions("--no-pipeline");
        Assert.assertFalse(JmlOption.PIPELINE.isSet(context));
        helpPipeline();
    }

    @Test
    public void testOption() {
        addOptions("--normal");
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) { /*@ assume b; */ /*@assert false;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  @Options("-progress")
                  public static void bassert2(boolean bb, boolean b) { /*@ assume b; */ /*@assert !bb;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert3(boolean bb, boolean b) { /*@ assume bb; */ /*@assert b;*/   }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Assert) in method bassert",75
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method bassert2",76
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method bassert3",77
        );
        String out = output();
        Assert.assertEquals(
              "Starting proof of tt.TestJava.bassert2(boolean,boolean) with prover !!!!\n" + 
              "Completed proof of tt.TestJava.bassert2(boolean,boolean) with prover !!!! - with warnings\n"
              ,out) ;
        Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testOption2() {
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                  @Options({"--progress","--check-feasibility=none"}) public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) { /*@ assume b; */ /*@assert false;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  @Options("--normal")
                  public static void bassert2(boolean bb, boolean b) { /*@ assume b; */ /*@assert !bb;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert3(boolean bb, boolean b) { /*@ assume bb; */ /*@assert b;*/   }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Assert) in method bassert",75
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method bassert2",76
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method bassert3",77
        );
        String out = output();
        org.junit.Assert.assertEquals(
                "Proving methods in tt.TestJava\n" +
                "Starting proof of tt.TestJava.TestJava() with prover !!!!\n" +
                "Completed proof of tt.TestJava.TestJava() with prover !!!! - no warnings\n" +
                "Starting proof of tt.TestJava.bassert(boolean,boolean) with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert(boolean,boolean) with prover !!!! - with warnings\n" +
                "Starting proof of tt.TestJava.bassert3(boolean,boolean) with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert3(boolean,boolean) with prover !!!! - with warnings\n" +
                "Completed proving methods in tt.TestJava\n" 
                ,out) ;
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testOption3() {
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                  @Options({"--progress","--check-feasibility=none"}) public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) { /*@ assume b; */ /*@ assert false;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  @Options("--normal")
                  public static void bassert2(boolean bb, boolean b) { /*@ assume b; */ /*@ assert !bb;*/   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert3(boolean bb, boolean b) { /*@ assume bb; */ /*@ assert b;*/   }
                }
                class A {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) { /*@ assume b; */ /*@ assert false;*/   }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (Assert) in method bassert",76
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method bassert2",77
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method bassert3",78
                ,"/tt/TestJava.java:17: verify: The prover cannot establish an assertion (Assert) in method bassert",76
        );
        String out = output();
        org.junit.Assert.assertEquals(
                "Proving methods in tt.TestJava\n" +
                "Starting proof of tt.TestJava.TestJava() with prover !!!!\n" +
                "Completed proof of tt.TestJava.TestJava() with prover !!!! - no warnings\n" +
                "Starting proof of tt.TestJava.bassert(boolean,boolean) with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert(boolean,boolean) with prover !!!! - with warnings\n" + 
                "Starting proof of tt.TestJava.bassert3(boolean,boolean) with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert3(boolean,boolean) with prover !!!! - with warnings\n" +
                "Completed proving methods in tt.TestJava\n" 
              ,out) ;
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testSkipped() {
    	main.addOptions("--progress","--show-skipped","--method=bassert","--exclude=tt.TestJava.bassert(boolean,boolean)","--check-feasibility=none");
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) {   }
                  //@ requires true;
                  //@ ensures true;
                  public static void bassert() {   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert2(boolean bb, boolean b) {    }
                  //@ requires bb;
                  //@ ensures true;
                  //@ skipesc
                  public static void bassert3(boolean bb, boolean b) {  }
                }
                """
        );
        String out = output();
        org.junit.Assert.assertEquals(
                "Proving methods in tt.TestJava\n" +
                "Skipping proof of tt.TestJava.TestJava() (Skipping tt.TestJava.TestJava because it does not match bassert)\n" +
                "Skipping proof of tt.TestJava.bassert(boolean,boolean) (Skipping tt.TestJava.bassert because it matches the exclusion tt.TestJava.bassert(boolean,boolean))\n" + 
                "Starting proof of tt.TestJava.bassert() with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert() with prover !!!! - no warnings\n" +
                "Skipping proof of tt.TestJava.bassert2(boolean,boolean) (Skipping tt.TestJava.bassert2 because it does not match bassert)\n" + 
                "Skipping proof of tt.TestJava.bassert3(boolean,boolean) (excluded by skipesc)\n" + 
                "Completed proving methods in tt.TestJava\n" 
              ,out) ;
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    /** Checks which methods of p.X and p.X.N the given value selects as --method, and that it skips the same ones as --exclude */
    void checkItems(String value, String... expected) {
        var symtab = com.sun.tools.javac.code.Symtab.instance(context);
        var names = com.sun.tools.javac.util.Names.instance(context);
        var maker = com.sun.tools.javac.tree.TreeMaker.instance(context);
        var utils = org.jmlspecs.openjml.Utils.instance(context);
        var options = JmlOptions.instance(context);
        var selected = new java.util.TreeSet<String>();
        var skipped = new java.util.TreeSet<String>();
        for (String className: new String[]{"p.X", "p.X$N"}) {
            var csym = symtab.getClass(symtab.unnamedModule, names.fromString(className));
            for (var sym: csym.members().getSymbols()) {
                if (!(sym instanceof com.sun.tools.javac.code.Symbol.MethodSymbol msym)) continue;
                var decl = maker.MethodDef(msym, null);
                String sig = org.jmlspecs.openjml.Utils.uniqueSymbolName(msym).substring("p.".length());
                options.put(JmlOption.METHOD, value);
                options.put(JmlOption.EXCLUDE, null);
                if (utils.filter(decl) == null) selected.add(sig);
                options.put(JmlOption.METHOD, null);
                options.put(JmlOption.EXCLUDE, value);
                if (utils.filter(decl) != null) skipped.add(sig);
            }
        }
        options.put(JmlOption.EXCLUDE, null);
        var exp = new java.util.TreeSet<String>(java.util.Arrays.asList(expected));
        if (!selected.equals(exp)) itemErrors.append("--method=" + value + " expected " + exp + " actual " + selected + "\n");
        if (!skipped.equals(exp)) itemErrors.append("--exclude=" + value + " expected " + exp + " actual " + skipped + "\n");
    }

    /** The differences found by checkItems, so that one run reports all of them */
    StringBuilder itemErrors = new StringBuilder();

    /** The rules by which an item of --method or --exclude matches a method (#1536) */
    @Test
    public void gitbug1536_items() {
        addOptions("--exclude=.*");
        helpEsc("p.X",
                """
                package p;
                public class X {
                  public X() {}
                  public X(int i) {}
                  public void m() {}
                  public void m(int i) {}
                  public void m(int i, String s) {}
                  public void m(String s) {}
                  public void xm() {}
                  public void xm(int i) {}
                  public <T> void g(T[] t) {}
                  public static class N { public N() {} public void m() {} }
                }
                """
        );
        String[] allm = { "X.m()", "X.m(int)", "X.m(int,java.lang.String)", "X.m(java.lang.String)" };
        // Names
        checkItems("p.X.m", allm);
        checkItems("m", "X.m()", "X.m(int)", "X.m(int,java.lang.String)", "X.m(java.lang.String)", "X.N.m()");
        checkItems(" p.X.m , xm ", "X.m()", "X.m(int)", "X.m(int,java.lang.String)", "X.m(java.lang.String)", "X.xm()", "X.xm(int)");
        checkItems("X.m");
        checkItems("X", "X.X()", "X.X(int)");
        checkItems("<init>", "X.X()", "X.X(int)", "X.N.N()");
        // Signatures
        checkItems("p.X.X()", "X.X()");
        checkItems("p.X.X(int)", "X.X(int)");
        checkItems("p.X.m()", "X.m()");
        checkItems("p.X.m(int,java.lang.String)", "X.m(int,java.lang.String)");
        checkItems("p.X.X();xm()", "X.X()", "X.xm()");
        // Ends of signatures, beginning with a whole name
        checkItems("m()", "X.m()", "X.N.m()");
        checkItems("X.m()", "X.m()");
        checkItems("m(int)", "X.m(int)");
        checkItems("m(java.lang.String)", "X.m(java.lang.String)");
        checkItems("g(T[])", "X.<T>g(T[])");
        // Regular expressions
        checkItems("p.X.m\\(\\)", "X.m()");
        checkItems("p.X.X\\(\\)", "X.X()");
        checkItems(".*String.*", "X.m(int,java.lang.String)", "X.m(java.lang.String)");
        checkItems("p.X.x.*", "X.xm()", "X.xm(int)");
        checkItems(".*\\.(X|xm)", "X.X()", "X.X(int)", "X.xm()", "X.xm(int)");
        checkItems("p\\.\\w*\\.xm", "X.xm()", "X.xm(int)");
        // Wildcards
        checkItems("*xm*", "X.xm()", "X.xm(int)");
        checkItems("x*", "X.xm()", "X.xm(int)");
        checkItems("*.N.*", "X.N.N()", "X.N.m()");
        checkItems("*X.m", allm);
        checkItems("*String*");
        checkItems("p.X.m(*)", allm);
        checkItems("m(*)", "X.m()", "X.m(int)", "X.m(int,java.lang.String)", "X.m(java.lang.String)", "X.N.m()");
        checkItems("p.X.m(int,*)", "X.m(int,java.lang.String)");
        checkItems("*(*String)", "X.m(int,java.lang.String)", "X.m(java.lang.String)");
        checkItems("m(*[])");
        checkItems("g(*[])", "X.<T>g(T[])");
        // Neither
        checkItems("[");
        checkItems("+m");
        Assert.assertEquals("", itemErrors.toString());
    }
    
    @Test
    public void testNoSkipped() {
    	main.addOptions("-progress","--no-show-skipped","--method=bassert","--exclude=tt.TestJava.bassert(boolean,boolean)","--check-feasibility=none");
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) {   }
                  //@ requires true;
                  //@ ensures true;
                  public static void bassert() {   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert2(boolean bb, boolean b) {    }
                  //@ requires bb;
                  //@ ensures true;
                  //@ skipesc
                  public static void bassert3(boolean bb, boolean b) {  }
                }
                """
        );
        String out = output();
        org.junit.Assert.assertEquals(
                "Proving methods in tt.TestJava\n" +
                "Starting proof of tt.TestJava.bassert() with prover !!!!\n" + 
                "Completed proof of tt.TestJava.bassert() with prover !!!! - no warnings\n" +
                "Completed proving methods in tt.TestJava\n" 
              ,out) ;
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testSkippedDefault() {
    	main.addOptions("--progress","--method=bassert","--exclude=tt.TestJava.bassert(boolean,boolean)","--check-feasibility=none");
        helpEsc("tt.TestJava",
                """
                package tt; import org.jmlspecs.annotation.*;
                public class TestJava {
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert(boolean bb, boolean b) {   }
                  //@ requires true;
                  //@ ensures true;
                  public static void bassert() {   }
                  //@ requires bb;
                  //@ ensures true;
                  public static void bassert2(boolean bb, boolean b) {    }
                  //@ requires bb;
                  //@ ensures true;
                  //@ skipesc
                  public static void bassert3(boolean bb, boolean b) {  }
                }
                """
        );
        String out = output();
        org.junit.Assert.assertEquals(
                """
                Proving methods in tt.TestJava
                Skipping proof of tt.TestJava.TestJava() (Skipping tt.TestJava.TestJava because it does not match bassert)
                Skipping proof of tt.TestJava.bassert(boolean,boolean) (Skipping tt.TestJava.bassert because it matches the exclusion tt.TestJava.bassert(boolean,boolean))
                Starting proof of tt.TestJava.bassert() with prover !!!!
                Completed proof of tt.TestJava.bassert() with prover !!!! - no warnings
                Skipping proof of tt.TestJava.bassert2(boolean,boolean) (Skipping tt.TestJava.bassert2 because it does not match bassert)
                Skipping proof of tt.TestJava.bassert3(boolean,boolean) (excluded by skipesc)
                Completed proving methods in tt.TestJava
                """
              ,out) ;
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testBadFeasibility() {
        expectedExit = 2;
        addOptions("--check-feasibility=xyz");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        ,"error: Unexpected value as argument for --check-feasibility: xyz",-1
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testQuotedFeasibility() {
        expectedExit = 2;
        addOptions("--check-feasibility","\"xyz\"");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        ,"error: Unexpected value as argument for --check-feasibility: xyz",-1
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testBadQuoted() {
        expectedExit = 2;
        addOptions("--check-feasibility","\"xyz");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        ,"error: Unexpected value as argument for --check-feasibility: \"xyz",-1
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testBadQuoted2() {
        expectedExit = 2;
        addOptions("--check-feasibility","\"");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        ,"error: Unexpected value as argument for --check-feasibility: \"",-1
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testQuotedKey() {
        expectedExit = 0;
        addOptions("\"--check-feasibility\"","none");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void nullDefault() {
        expectedExit = 0;
        addOptions("--method=","--check");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testWhitespace() {
        expectedExit = 1;
        addOptions("--check","--require-white-space=false");
        helpEsc("tt.TestJava", "package tt; /*@zzz*/ public class TestJava {}"
                ,"/tt/TestJava.java:1: error: Unexpected or misspelled JML token: zzz",16
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testWhitespace2() {
        expectedExit = 0;
        addOptions("--check","--require-white-space=true");
        helpEsc("tt.TestJava", "package tt; /*@zzz*/ public class TestJava {}"
        );
        org.junit.Assert.assertTrue(output().isEmpty());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
   }
    
    @Test
    public void testDebugFeasibility() {
        expectedExit = 0;
        addOptions("--check-feasibility=debug:100");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals(
                """
                Proving methods in tt.TestJava
                Starting proof of tt.TestJava.TestJava() with prover !!!!
                Completed proof of tt.TestJava.TestJava() with prover !!!! - no warnings
                Completed proving methods in tt.TestJava
                """
                ,output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void testAllFeasibility() {
        expectedExit = 0;
        addOptions("--check-feasibility=all");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("", output());
        org.junit.Assert.assertEquals("", errorOutput());
    }
    
    @Test
    public void oldDirs() {
        expectedExit = 0;
        addOptions("-dirs");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: [deprecated] Option -dirs is deprecated in favor of --dirs",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void oldDir() {
        expectedExit = 0;
        addOptions("-dir=.");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: [deprecated] Option -dir is deprecated in favor of --dir",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dirs() {
        expectedExit = 0;
        addOptions("--dirs=p,q");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
                ,"warning: Ignoring q (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dirsDup() {
        expectedExit = 0;
        addOptions("--dirs=p","--dirs=q");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
                ,"warning: Ignoring q (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dirss() {
        expectedExit = 0;
        addOptions("--dirs","p","--","Test.java");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dir() {
        expectedExit = 0;
        addOptions("--dir=p");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dirDup() {
        expectedExit = 0;
        addOptions("--dir","p","--dir=q");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
                ,"warning: Ignoring q (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void dirx() {
        expectedExit = 0;
        addOptions("--dir","p");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: Ignoring p (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void negDirs() {
        expectedExit = 0;
        addOptions("--no-dirs");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: -no is not permitted on --dirs (ignored)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void negDir() {
        expectedExit = 0;
        addOptions("--no-dir","p");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: no- is only permitted for boolean options (and --warn)",-1
                ,"warning: Ignoring p (not a file or folder)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void badBool() {
        expectedExit = 0;
        addOptions("--show-summary=yyy");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: This command-line option is not supposed to have a parameter: --show-summary",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void okBool() {
        expectedExit = 0;
        addOptions("--show-summary=false","--check");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void negDefault() {
        expectedExit = 0;
        addOptions("--no-show-summary=");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: no- is not permitted with set-to-default (empty string after = character)",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void negWarn() {
        expectedExit = 0;
        addOptions("--no-warn=implicit-everything");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void nullProperties() {
        expectedExit = 0;
        addOptions("--properties",null);
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: --properties requires a non-null, non-empty argument",-1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    @Test
    public void keysNull() {
        expectedExit = 0;
        addOptions("--keys",null);
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
   }

    @Test
    public void keysEmpty() {
        expectedExit = 0;
        addOptions("--keys","");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    @Test
    public void stringDefault() {
        expectedExit = 0;
        addOptions("--check","--show");
        helpEsc("tt.TestJava", "package tt; public "
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    @Test
    public void helpBadEmpty() {
        expectedExit = 0;
        addOptions("--help=");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: No detailed help available for ''", -1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    @Test
    public void helpBad() {
        expectedExit = 0;
        addOptions("--help=zzz");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
                ,"warning: No detailed help available for 'zzz'", -1
        );
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    @Test
    public void helpWarn() {
        expectedExit = 0;
        addOptions("--help=warn");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("Help: --help=warn   Subcommands: none all list reset\nImplemented warning keys: [deprecated, implicit-everything, implicit-helper, jml-lint, literal-divide-by-zero, missing-measured-by, missing-semicolon, missing-specs, missing-specs-path, strict-jml]\n",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    @Test
    public void helpInfer() {
        expectedExit = 0;
        addOptions("--help=infer");
        helpEsc("tt.TestJava", "package tt; public class TestJava {}"
        );
        org.junit.Assert.assertEquals("Help: --help=infer   Subcommands: none all list reset show\nImplemented specification inference keys: [loop-assigns]\n",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }

    /** Simple test of output capturing */
    @Test
    public void checkStdout() {
        this.out.println("OUT");
        org.junit.Assert.assertEquals("OUT\n",output());
        org.junit.Assert.assertTrue(errorOutput().isEmpty());
    }
    
    /** Simple test of error output capturing */
    @Test
    public void checkStderr() {
        System.err.println("ERROR");
        org.junit.Assert.assertEquals("",output());
        org.junit.Assert.assertEquals("ERROR\n",errorOutput());
    }
}

