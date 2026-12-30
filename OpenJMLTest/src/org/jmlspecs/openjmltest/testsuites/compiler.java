package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.JmlTestSuite;

import java.io.ByteArrayOutputStream;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.fail;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.assertFalse;
import org.junit.*;
import org.junit.rules.TestName;

// FIXME - compare to release tests!!!!!!
// FIXME - these tests set various static stuff (Main.useJML) -- how is this thread safe?

/** Tests running the tool as if from the command-line (for typechecking);
 * includes erroneous command-line argument combinations and combinations
 * of class, source, and specs paths. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class compiler extends JmlTestSuite{

    public static final String src = "test/compiler/";

    @Rule
    public TestName name = new TestName();

    boolean capture = true;
    String expectedFile = null;

    @Before
    public void setUp() throws Exception {
        //capture = false; print = true;
        if (capture) collectSystemOutput(true);
    }

    @After
    public void tearDown() {
        // Do this just in case the test fails without having reset the streams
    }

    /** This is a helper method that runs the compiler on the given set of
     * command-line arguments, checking the result
     * @param args the command-line arguments
     * @param expectedExitCode the expected exit code (0=OK, 1=completed with error messages
     *      2=command-line problems, 3=system errors, 4=abort)
     * @param all whether the expected output is all of (0) or just the prefix
     *      of (1) or a part of (2) the actual output
     * @param output the expected standard output and standard err; if the second String is absent, then the stderr is expected to be empty 
     */
    public void helper(String[] args, int expectedExitCode, int all, String ... output) {
        int exitCode = 4;
        try {
            exitCode = org.jmlspecs.openjml.Main.execute(args);
        } finally {
            if (capture) collectSystemOutput(false);
        }
        // Depending on how the log is setup, error output can go to either bout or berr
        String actualOutput = output();
        String actualErr = errorOutput();

        String expected;
        String expectedErr = "";
        if (expectedFile != null) {
            try {
                expected = new String(java.nio.file.Files.readAllBytes(java.nio.file.Paths.get(expectedFile)));
            } catch (Exception ee) {
                expected = null;
                org.junit.Assert.fail(ee.toString());
            }
        } else {
            expected = JmlTestSuite.doReplacements(output[0]);
            if (output.length > 1) {
                expectedErr = JmlTestSuite.doReplacements(output[1]);
            }
        }
        // Line ends and path separators as on Linux and macOS (as OutputCompare.compareFiles does)
        actualOutput = actualOutput.replace("\r", "").replace('\\', '/');
        actualErr = actualErr.replace("\r", "").replace('\\', '/');
        expected = expected.replace("\r", "").replace('\\', '/');
        actualOutput = removeNotes(actualOutput);

        if (print) this.out.println("EXPECTING: " + expected);
        print = false;
        if (print) this.out.println("ACTUAL OUT: " + actualOutput);
        if (print) this.out.println("ACTUAL ERR: " + actualErr);
        if (capture) try {
            String tail = "";
            if (print) this.out.println("TEST: " + getTestName() + " exit=" + exitCode + eol + actualErr);
            if (all==0) assertEquals("The error message is wrong", expected, actualOutput);
            else if (all == 1 && !actualOutput.startsWith(expected)) {
                fail("Output does not begin with: " + expected + eol + "Instead is: " + actualOutput);
            } else if (all == 2 && actualOutput.indexOf(expected) == -1 ) {
                fail("Output does not contain: " + expected + eol + "Instead is: " + actualOutput);
            }
            if (output.length > 1) {
                expectedErr = expectedErr.replaceAll("\r", "").replace('\\', '/');
                if (all == 0) {
                    assertEquals("The err out is wrong", expectedErr, actualErr);
                } else if (all == 1 && (actualErr.indexOf(expectedErr) == -1)) {
                    fail("Error output does not contain: " + expectedErr + eol + "Instead is: " + actualErr);
                }
            }
            assertEquals("The exit code is wrong",expectedExitCode,exitCode);
        } catch (AssertionError ex) {
            if (!print) {
                this.out.println("TEST: " + getTestName() + " exit=" + exitCode);
                this.out.println("ACTUAL OUT: " + actualOutput);
                this.out.println("ACTUAL ERR: " + actualErr);
            }
            throw ex;
        }
    }

    public String removeNotes(String input) {
        while (true) {
            int p = input.indexOf("Note: ");
            if (p < 0) break;
            int q = input.indexOf("\n",p);
            input = input.substring(0, p) + input.substring(q+1);
        }
        return input;
    }

    /** Tests a null argument for the args */
    @Test
    public void testTopLevelCompiler() throws Exception {
        String failureMessage = "error: The main entry point org.jmlspecs.openjml.Main.main was called with a null argument" + eol;
        helper(null,2,-1,failureMessage);
    }

    /** Test with no arguments at all (empty array for args), which should
     * produce the help message. */
    @Test
    public void testNoArgs() throws Exception {
        String failureMessage =
                """
                Usage: openjml <options> <source files>
                Use option '-?' to list options
                """;
        helper(new String[]{},2,1,failureMessage);
    }

    /** Tests an unknown option */
    @Test
    public void testBadOption() throws Exception {
        String failureMessage =
                """
                error: invalid flag: -ZZZ
                Usage: openjml <options> <source files>
                use --help for a list of possible options
                """;
        helper(new String[]{"-ZZZ",src + "testNoErrors/A.java"},2,0,failureMessage);
    }

    /** Tests a bad command */
    @Test
    public void testBadCommand() throws Exception {
        String failureMessage = "error: Invalid parameter to the --command option: zzz" + eol;
        helper(new String[]{"-command=zzz",src + "testNoErrors/A.java"},
                2,0,
                failureMessage);
    }

    /** Tests setting the specs path through the command-line option, by using non-existent 
     * directories that then get complaints
     * @throws Exception
     */
    @Test
    public void testSpecPath() throws Exception {
        helper(new String[]
                {"-classpath","cpath"+z+"cpath2",
                        "-sourcepath","spath",
                        "--specs-path","A"+z+"$SY"+z+"$CP"+z+"$SP"+z+"Z",
                        src + "testNoErrors/A.java"},
                0,
                1,
                //                  "openjml: file not found: A.java" + eol +
                //                  "Usage: openjml <options> <source files>" + eol +
                //                  "use -help for a list of possible options" + eol +
                "warning: [missing-specs-path] A specification path directory does not exist: A ($ROOT/OpenJML/OpenJMLTest)" + eol +
                "warning: [missing-specs-path] A specification path directory does not exist: cpath ($ROOT/OpenJML/OpenJMLTest)" + eol +
                "warning: [missing-specs-path] A specification path directory does not exist: cpath2 ($ROOT/OpenJML/OpenJMLTest)" + eol +
                "warning: [missing-specs-path] A specification path directory does not exist: spath ($ROOT/OpenJML/OpenJMLTest)" + eol +
                "warning: [missing-specs-path] A specification path directory does not exist: Z ($ROOT/OpenJML/OpenJMLTest)" + eol
                );  // FIXME
    }

    /** Tests a recursive definition for the specspath */
    @Test
    public void testRecursiveCP() throws Exception {
        helper(new String[]
                { "-classpath",src + "testNoErrors"+z+"$CP",
                        src + "testNoErrors/A.java",  
                },0,0,
                "warning: $CP is included in the specs path recursively or multiple times"+eol
                + "1 warning" + eol);
    }

    /** Test verbose with no specs used */
    @Test
    public void testDuplicateParse() throws Exception {
        helper(new String[]
                { "-classpath",src + "testNoErrors"+z+"bin",
                        src + "testNoErrors/A.java", "-jmlverbose" 
                },0,2,
                "",
                """
                entering test/testNoErrors/A.java
                  completed entering test/testNoErrors/A.java
                typechecking A
                No specs for java.lang.Object
                typechecked A
                """
                );
    }


    /** Test that specs in the java file are ignored */
    @Test
    public void testIgnoreJava() throws Exception {
        helper(new String[]
                { "-classpath",src + "testJavaErrors"+z+"bin",
                        src + "testJavaErrors/A.java"
                },0,2,
                "",
                """
                entering test/testJavaErrors/A.java
                  completed entering test/testJavaErrors/A.java
                No specs for java.lang.annotation.Annotation
                No specs for org.jmlspecs.annotation.Ghost
                typechecking A
                No specs for java.lang.Object
                typechecked A
                """
                );
    }

    /** Test that the source path is used to find input java files */
    @Test
    public void testSourcePath() throws Exception {
        helper(new String[]
                { "-classpath"," ",
                        "-sourcepath",src + "testNoErrors",
                        src + "testNoErrors/A.java",  
                },0,0,
                "",
                "");
    }

    /** Tests using source path but including java spec files - may encounter
     * compilation warnings in the spec files as they evolve.
     * Uses source for classpath.
     * @throws Exception
     */ // FIXME - clean up the unchecked casts
    @Test
    public void testSourcePathX() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        src + "testNoErrors/A.java"
                },0,0
                ,""
                );
    }

    /** Tests using having a .jml file on the command line.
     * @throws Exception
     */   // FIXME - may want to figure out how to act on the jml files
    @Test
    public void testJML() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        src + "testNoErrors/A.jml"
                },2,0
                ,"warning: .jml files on the command-line are ignored: " + src + "testNoErrors/A.jml" + eol +
                "error: no source files" + eol
                );
    }

    /** Tests using having a .jml file on the command line, but the corresponding
     * Java file has a type error.
     * @throws Exception
     */ 
    @Test
    public void testJML1() throws Exception {
        //print = true;
        helper(new String[]
                { "-sourcepath",src + "testJavaErrors2",
                        "--specs-path",src + "testJavaErrors2",
                        src + "testJavaErrors2/A.java"
                },1,1
                ,src + "testJavaErrors2/A.java:2: error: incompatible types"
                );
    }

    /** Tests using having a .jml file on the command line, but the corresponding
     * Java file has a type error.
     * @throws Exception
     */ 
    @Test
    public void testJML1A() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testJavaParseErrors",
                        "--specs-path",src + "testJavaParseErrors"
                },2,0
                ,"error: no source files" + eol
                );
    }

    /** Tests using having a .jml file on the command line, but the corresponding
     * Java file has a type error - but in the JML, so it is ignored since there 
     * already is a specs file.
     * @throws Exception
     */ 
    @Test
    public void testJML1B() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testJavaErrors",
                        "--specs-path",src + "testJavaErrors",
                        src + "testJavaErrors/A.java"
                },0,0,
                ""
                );
    }

    /** Tests having a .jml file on the command line.
     * @throws Exception
     */ 
    @Test
    public void testNoSource() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoSource",
                        src + "testNoSource/A.jml"
                },2,1
                ,"warning: .jml files on the command-line are ignored: test/compiler/testNoSource/A.jml" + eol +
                 "error: no source files" + eol 
                );
    }

    /** Tests using having a .jml file on the command line.
     * @throws Exception
     */ 
    @Test
    public void testNoErrors() throws Exception {
        helper(new String[]
                { "-sourcepath"," ",
                        src + "testNoErrors/A.jml"
                },2,1
                ,"warning: .jml files on the command-line are ignored: test/compiler/testNoErrors/A.jml" + eol +
                 "error: no source files" + eol 
                );
    }

    @Test
    public void testNoSourceParseError() throws Exception {
        helper(new String[]
                { "-sourcepath"," ",
                        src + "testNoSourceParseError/A.jml"
                },2,1
                ,"warning: .jml files on the command-line are ignored: test/compiler/testNoSourceParseError/A.jml" + eol +
                 "error: no source files" + eol 
                );
    }

    @Test
    public void testNoSourceTypeError() throws Exception {
        helper(new String[]
                { "-sourcepath"," ",
                        src + "testNoSourceTypeError/A.jml"
                },2,1
                ,"warning: .jml files on the command-line are ignored: test/compiler/testNoSourceTypeError/A.jml" + eol +
                 "error: no source files" + eol 
                );
    }

    // FIXME - the jml and class files do not match - we should get type errors
    // FIXME - jml files on command-line are ignored
    @Test
    public void testNoSourceWithClass() throws Exception {
        helper(new String[]
                { "-classpath", src + "testNoSourceWithClass",
                        "-sourcepath"," ",
                        "--specs-path", src + "testNoSourceWithClass",
                        src + "testNoSourceWithClass/A.jml"
                },2,1
                ,"warning: .jml files on the command-line are ignored: test/compiler/testNoSourceWithClass/A.jml" + eol +
                 "error: no source files" + eol 
                );
    }

    /** Checks that -nowarn turns off warnings. */
    @Test
    public void testWarnings() throws Exception {
        helper(new String[]
                { "-nowarn", 
                        src + "testWarnings/A.java"
                },0,0
                ,""
                );
    }

    /** Checks that -Werror turns warnings into errors */  // FIXME - not working
    @Test
    public void testJML6Werror() throws Exception {
        helper(new String[]
                { "-Werror",
                        src + "testWarnings/A.java"
                },1,0
                ,src + "testWarnings/A.java:3: warning: [jml-lint] There is no point to a specification case having more visibility than its method"+eol
                +"  //@ public normal_behavior"+eol
                +"      ^"+eol
                +"error: warnings found and -Werror specified"+eol
                +"1 error"+eol
                +"1 warning"+eol
                );
    }

    /** Checks that -Werror turns warnings into errors */
    @Test
    public void testJML6WerrorA() throws Exception {
        helper(new String[]
                { "-Werror",
                        "--specs-path",src + "testNoErrors", // protects against spec errors in A.java
                        src + "testWarnings/A.java"
                },0,0
                ,""
                );
    }

    /** Checks that -Werror turns warnings into errors */  // FIXME - not working
    @Test
    public void testJML6WerrorB() throws Exception {
        helper(new String[]
                { "-Werror",
                        "-sourcepath",src + "testNoErrors", // is also the spec path, so protects against spec errors in A.java
                        "--specs-path","",
                        src + "testWarnings/A.java"
                },0,0
                ,""
                );
    }

    /** Checks that -Werror turns warnings into errors */  // FIXME - not working
    @Test
    public void testJML6WerrorC() throws Exception {
        helper(new String[]
                { "-Werror",
                        "-sourcepath",src + "testNoErrors", // is also the spec path, so protects against spec errors in A.java
                        src + "testWarnings/A.java"
                },0,0
                ,""
                );
    }

    /** Checks that -Werror turns warnings into errors */
    @Test
    public void testJML6WerrorD() throws Exception {
        helper(new String[]
                { "-Werror",
                        "-classpath", "ZZZZZ", // does not exist, but is not part of the specs path
                        src + "testWarnings/A.java"
                },1,0
                ,"warning: [missing-specs-path] A specification path directory does not exist: ZZZZZ (" + JmlTestSuite.repo + "/OpenJMLTest)"+eol
                +"error: warnings found and -Werror specified"+eol
                +"1 error"+eol
                +"1 warning"+eol
                );   // FIXME - duplicate 'warning' above
    }

    /** Tests using source path but including java spec files - may encounter
     * compilation warnings in the spec files as they evolve.
     * Uses bin for classpath.
     * @throws Exception
     */
    @Test
    public void testSourcePathXB() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        "--specs-path","../../Specs/specs",
                        src + "testNoErrors/A.java"
                },0,0
                ,""
                );
    }

    // This test requires jmlruntime.jar to have been created - run the Makefile
    // in the OpenJML project
    /** Tests using the runtime jar */
    @Test 
    public void testSourcePath4() throws Exception {
        if (!new java.io.File("../OpenJMLsrc/release-temp/jmlruntime.jar").exists()) {
            // setUp redirected System.out/err for capturing; helper, which restores them, is not called here
            if (capture) collectSystemOutput(false);
            this.err = savederr;  // FIXME
            this.out = savedout;
            this.out.println("The testSourcePath4 test depends on having a release version of jmlruntime.jar in the jars directory.  It will not be run until a release has been built.");
        } else {
            helper(new String[]
                    { "-classpath","../OpenJMLsrc/release-temp/jmlruntime.jar",
                            "-sourcepath",src + "testNoErrors",
                            "--specs-path","",
                            src + "testNoErrors/A.java",  
                    },0,0,"",
                    "");
        }
    }

    /** Tests using class, source and specs path */
    @Test
    public void testSourcePath5() throws Exception {
        helper(new String[]
                { "-classpath","bin",
                        "-sourcepath",src + "testNoErrors",
                        "--specs-path","",
                        src + "testNoErrors/A.java", 
                },0,0,"",
                "");
    }

    @Test
    public void testSourcePath2() throws Exception {
        helper(new String[]
                { "-classpath","bin",
                        "-sourcepath",src + "testNoErrors",
                        src + "testNoErrors/A.java"
                },0,0,"",
                "");
    }

    /** Tests that super files are read and processed */
    @Test
    public void testSuperRead() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        src + "testSuperRead/A.java"
                },1,1
                ,src + "testSuperRead/B.jml:3: error: This JML modifier is not allowed for a type declaration"
                );
    }

    // Tests of -java are in runscripts.javaOnly; -java no longer affects later runs in the JVM (#1140, testJavaThenJml)

    /** Tests an invalid use of key */
    @Test
    public void testKeys() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        src + "testKeys/D.java"
                },0,0
                ,""
                );
    }

    /** Tests a single negative key that guards a line with an error */
    @Test
    public void testKeys1() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        src + "testKeys/A.java"
                },1,1
                ,src + "testKeys/A.java:4: error: cannot find symbol"
                );
    }

    /** Tests a single negative key that guards a line with an error */
    @Test
    public void testKeys1a() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K2",
                        src + "testKeys/A.java"
                },1,1
                ,src + "testKeys/A.java:4: error: cannot find symbol"
                );
    }

    /** Tests a single negative key that guards a line with an error */
    @Test
    public void testKeys2() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K1",
                        src + "testKeys/A.java"
                },0,1
                ,""
                );
    }

    /** Tests a single positive key that guards a line with an error */
    @Test
    public void testKeys3() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K2",
                        src + "testKeys/B.java"
                },1,1
                ,src + "testKeys/B.java:4: error: cannot find symbol"
                );
    }

    /** Tests a single positive key that guards a line with an error */
    @Test
    public void testKeys4() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        src + "testKeys/B.java"
                },0,0
                ,""
                );
    }

    /** Tests a single positive key that guards a line with an error */
    @Test
    public void testKeys4a() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K3",
                        src + "testKeys/B.java"
                },0,0
                ,""
                );
    }

    /** Tests a single positive key that guards a line with an error */
    @Test
    public void testKeys5() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K4,K2",
                        src + "testKeys/C.java"
                },0,0
                ,""
                );
    }

    /** Tests a single positive key that guards a line with an error */
    @Test
    public void testKeys6() {
        helper(new String[]
                { "-classpath","bin", 
                        "-sourcepath",src,
                        "--specs-path",src,
                        "-keys","K2,K3",
                        src + "testKeys/C.java"
                },1,1
                ,src + "testKeys/C.java:10: error: cannot find symbol"
                );
    }

    /** Tests an unmatched quote */
    @Test
    public void testBadEqual() {
        helper(new String[]
                { "--zzz=yyy"
                },2,0
                ,
                """
                error: invalid flag: --zzz=yyy
                Usage: openjml <options> <source files>
                use --help for a list of possible options
                """
                );
    }

    /** Tests an unmatched quote */
    @Test
    public void testOrphanQuote() {
        helper(new String[]
                { "\""
                },2,0
                ,"""
                 error: invalid flag: "
                 Usage: openjml <options> <source files>
                 use --help for a list of possible options
                 """
                );
    }

    /** Tests an unmatched quote with content */
    @Test
    public void testOrphanQuote2() {
        helper(new String[]
                { "\"--check"
                },2,0
                ,
                """
                error: invalid flag: "--check
                Usage: openjml <options> <source files>
                use --help for a list of possible options
                """
                );
    }

    // FIXME - perhaps this should be in typechecking or esc tests
    @Test
    public void testModelBug() throws Exception {
        helper(new String[]
                {   //"-Xlint:unchecked",
                        src+"testModelBug/ModelClassExampleBug.java",
                        src+"testModelBug/ModelClassExampleBugSub.java",
                        src+"testModelBug/ModelClassExampleBugSub2.java"
                },1,0
                ,src+"testModelBug/ModelClassExampleBugSub.java:9: error: non-static type variable E cannot be referenced from a static context" + eol +
                "    public static class SIndexedContents extends ModelClassExampleBug<E>.SContents { // ERROR" + eol +
                "                                                                      ^" + eol +
                src+"testModelBug/ModelClassExampleBugSub2.java:9: error: non-static type variable E cannot be referenced from a static context" + eol +
                "        public static model class SMIndexedContents extends ModelClassExampleBug<E>.SMContents { // ERROR" + eol +
                "                                                                                 ^" + eol +
                src+"testModelBug/ModelClassExampleBugSub.java:9: error: cannot select a static class from a parameterized type" + eol +
                "    public static class SIndexedContents extends ModelClassExampleBug<E>.SContents { // ERROR" + eol +
                "                                                                        ^" + eol +
                src+"testModelBug/ModelClassExampleBugSub2.java:9: error: cannot select a static class from a parameterized type" + eol +
                "        public static model class SMIndexedContents extends ModelClassExampleBug<E>.SMContents { // ERROR" + eol +
                "                                                                                   ^" + eol +
                "4 errors" + eol
                );
    }

    /** ESC proof attempts are limited to 300 s by default (#997) */
    @Test
    public void testTimeoutDefault() {
        // setUp redirected System.out/err for capturing; helper, which restores them, is not called here
        if (capture) collectSystemOutput(false);
        org.junit.Assert.assertEquals("300", org.jmlspecs.openjml.JmlOption.TIMEOUT.defaultValue());
    }

    /** --timeout=0 still means no limit: accepted, and ESC runs as usual (#997) */
    @Test
    public void testTimeoutZero() {
        helper(new String[] {"--esc","--timeout=0","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "");
    }

    @Test
    public void testOptionLang() {
        helper(new String[] {"--lang=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected one of [jml, openjml] for --lang: zzz
                1 warning
                """);
    }

    @Test
    public void testOptionLang0() {
        helper(new String[] {"--lang=\"\"","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected one of [jml, openjml] for --lang: ""
                1 warning
                """);
    }

    @Test
    public void testOptionLang1() {
        helper(new String[] {"--lang=\" \"","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected one of [jml, openjml] for --lang: " "
                1 warning
                """);
    }

    @Test
    public void testOptionLang2() {
        helper(new String[] {"\"--lang= \"","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "warning: Command-line argument error: Expected one of [jml, openjml] for --lang:  \n1 warning\n"
                );
    }

    @Test
    public void testOptionLang3() {
        helper(new String[] {"--lang=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionArith() {
        helper(new String[] {"--arithmetic-failure=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: The value of the --arithmetic-failure option or the org.openjml.option.arithmetic-failure property should be one of 'hard', 'soft', or 'quiet': zzz
                1 warning
                """);
    }

    @Test
    public void testOptionArithHard() {
        helper(new String[] {"--arithmetic-failure=hard","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionArithSoft() {
        helper(new String[] {"--arithmetic-failure=soft","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionArithQuiet() {
        helper(new String[] {"--arithmetic-failure=quiet","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionArithNo() {
        helper(new String[] {"--no-arithmetic-failure=hard","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: no- is only permitted for boolean options (and --warn)
                1 warning
                """);
    }

    @Test
    public void testOptionArithNoDef() {
        helper(new String[] {"--no-arithmetic-failure=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: no- is not permitted with set-to-default (empty string after = character)
                1 warning
                """);
    }

    // --no-split takes no value, so it must not consume the next argument (#1180)
    @Test
    public void gitbug1180_OptionNoSplitBeforeFile() {
        helper(new String[] {"--no-split",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void gitbug1180_OptionNoSplitBeforeOption() {
        helper(new String[] {"--no-split","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionBV() {
        helper(new String[] {"--esc-bv=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    // auto was removed (#1391): the warning, then the default
    @Test
    public void testOptionBVAuto() {
        helper(new String[] {"--esc-bv=auto","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected 'mixed', 'true' (or 'all') or 'false' (or 'none') for --esc-bv: auto
                1 warning
                """);
    }

    @Test
    public void testOptionBVMixed() {
        helper(new String[] {"--esc-bv=mixed","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "",
                """
                """);
    }

    @Test
    public void testOptionBVAll() {
        helper(new String[] {"--esc-bv=all","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "",
                """
                """);
    }

    @Test
    public void testOptionBVNone() {
        helper(new String[] {"--esc-bv=none","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "",
                """
                """);
    }

    @Test
    public void testOptionBVTrue() {
        helper(new String[] {"--esc-bv=true","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "",
                """
                """);
    }

    @Test
    public void testOptionBVFalse() {
        helper(new String[] {"--esc-bv=false","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionBVBad() {
        helper(new String[] {"--esc-bv=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected 'mixed', 'true' (or 'all') or 'false' (or 'none') for --esc-bv: zzz
                1 warning
                """);
    }

    @Test
    public void testOptionInfer() {
        helper(new String[] {"--infer=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: In --(no-)infer, 'zzz' is not a valid infer key; see --help=infer
                1 warning
                """);
    }

    @Test
    public void testOptionInferNone() {
        helper(new String[] {"--infer=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionInferEmpty() {
        helper(new String[] {"--infer=,","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionInferWS() {
        helper(new String[] {"--infer= ,,\t","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: In --(no-)infer, ' ' is not a valid infer key; see --help=infer
                warning: In --(no-)infer, '' is not a valid infer key; see --help=infer
                warning: In --(no-)infer, '\t' is not a valid infer key; see --help=infer
                3 warnings
                """);
    }

    @Test
    public void testOptionWarn() {
        helper(new String[] {"--warn=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: In --(no-)warn, 'zzz' is not a valid warning key; see --help=warn
                1 warning
                """);
    }

    @Test
    public void testOptionWarnNone() {
        helper(new String[] {"--warn=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionWarnEmpty() {
        helper(new String[] {"--warn=,","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionWarnWS() {
        helper(new String[] {"--warn= ,,\t","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: In --(no-)warn, ' ' is not a valid warning key; see --help=warn
                warning: In --(no-)warn, '' is not a valid warning key; see --help=warn
                warning: In --(no-)warn, '\t' is not a valid warning key; see --help=warn
                3 warnings
                """);
    }

    @Test
    public void testOptionWarnOK() {
        helper(new String[] {"--warn=implicit-everything","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionWarnNeg() {
        helper(new String[] {"--no-warn=implicit-everything","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionVerboseness() {
        helper(new String[] {"--verboseness=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: The value of the --verboseness option or the org.openjml.option.verboseness property should be the string representation of an integer: "zzz"
                1 warning
                """);
    }

    @Test
    public void testOptionVerbosenessDef() {
        helper(new String[] {"--verboseness=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionVerbosenessWS() {
        helper(new String[] {"--verboseness= ","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: The value of the --verboseness option or the org.openjml.option.verboseness property should be the string representation of an integer: ""
                1 warning
                """);
    }

    @Test
    public void testOptionFeas() {
        helper(new String[] {"--check-feasibility=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionFeasDebug() {
        helper(new String[] {"--check-feasibility=debug:x","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSource() {
        helper(new String[] {"--rac-show-source=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSource1() {
        helper(new String[] {"--rac-show-source=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected 'none', 'line' or 'source' for --rac-show-source : zzz
                1 warning
                """);
    }

    @Test
    public void testOptionMaxWarnings() {
        helper(new String[] {"--esc-max-warnings=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 2, 0,
                """
                error: Expected a number or 'all' as argument for --esc-max-warnings: zzz
                """);
    }

    @Test
    public void testOptionMaxWarnings0() {
        helper(new String[] {"--esc-max-warnings=0","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionMaxWarningsAll() {
        helper(new String[] {"--esc-max-warnings=all","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionMaxWarningsEmpty() {
        helper(new String[] {"--esc-max-warnings= ","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 2, 0,
                "error: Expected a number or 'all' as argument for --esc-max-warnings:  \n"
                );
    }

    @Test
    public void testOptionMaxWarningsNegative() {
        helper(new String[] {"--esc-max-warnings=-10","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionMaxWarningsPositive() {
        helper(new String[] {"--esc-max-warnings=1","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSourceBad() {
        helper(new String[] {"--rac-show-source=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                warning: Command-line argument error: Expected 'none', 'line' or 'source' for --rac-show-source : zzz
                1 warning
                """);
    }

    @Test
    public void testOptionRacShowSourceLine() {
        helper(new String[] {"--rac-show-source=line","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSourceNone() {
        helper(new String[] {"--rac-show-source=none","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSourceSource() {
        helper(new String[] {"--rac-show-source=source","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionRacShowSourceWS() {
        helper(new String[] {"--rac-show-source= ","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                "warning: Command-line argument error: Expected 'none', 'line' or 'source' for --rac-show-source :  \n1 warning\n"
                );
    }

    @Test
    public void testOptionRacShowSourceDef() {
        helper(new String[] {"--rac-show-source=","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 0, 0,
                """
                """);
    }

    @Test
    public void testOptionMissingModelRep() {
        helper(new String[] {"--rac-missing-model-field-rep=zzz","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"}, 2, 0,
                """
                error: Command-line argument error: Expected one of zero zero-quiet skip skip-quiet fail fail-quiet for --rac-missing-model-field-rep : zzz
                """);
    }

    @Test
    public void testModelBug2() throws Exception {
        helper(new String[]
                {   //"-Xlint:unchecked",
                        src+"testModelBug2/NonGenericModelClassExampleBug.java",
                        src+"testModelBug2/NonGenericModelClassExampleBugSub.java",
                },0,0
                ,""
                );
    }

    @Test
    public void testExtension1() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        "-lang=jml",
                        "--extensions=X", // Ignored when strict
                        src + "testNoErrors/A.java"
                },0,0
                ,""
                );
    }

    @Test
    public void testExtension2() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        "--extensions=X",
                        src + "testNoErrors/A.java"
                },2,1
                ,"error: Failed to load extension X: No such package found"
                ,""
                );
    }

    /** --extensions is processed by every compilation in a JVM, not just the first (#1026) */
    @Test
    public void testExtension3() throws Exception {
        org.jmlspecs.openjml.Main.execute(new String[] { "-sourcepath",src + "testNoErrors", src + "testNoErrors/A.java" });
        collectSystemOutput(false); // discard the first compilation's output
        collectSystemOutput(true);
        helper(new String[]
                { "-sourcepath",src + "testNoErrors",
                        "--extensions=X",
                        src + "testNoErrors/A.java"
                },2,1
                ,"error: Failed to load extension X: No such package found"
                ,""
                );
    }

    /** A source file that cannot be read gives the ordinary 'error reading' error, not an internal error */
    @Test
    public void testUnreadableSource() throws Exception {
        java.io.File dir = java.nio.file.Files.createTempDirectory("unreadable").toFile();
        java.io.File f = new java.io.File(dir, "A.java");
        java.nio.file.Files.writeString(f.toPath(), "public class A {}\n");
        try {
            f.setReadable(false);
            // Where a file cannot be made unreadable (e.g. on Windows, or as root) there is nothing to test.
            // (A plain return: OpenJMLTestRunner would count an Assume failure as a test failure.)
            if (f.canRead()) {
                if (capture) collectSystemOutput(false); // as helper would; otherwise later output, including the summary, is lost
                return;
            }
            helper(new String[] { "--check", f.getPath() }, 1, 2, "error: error reading " + f.getPath());
        } finally {
            f.setReadable(true);
            f.delete();
            dir.delete();
        }
    }

    @Test @Ignore // FIXME - have not yet fixed how extensions are found
    public void testExtension() throws Exception {
        helper(new String[]
                { "-sourcepath",src + "testExtension",
                        "--extensions=ext",
                        src + "testExtension/A.java"
                },0,0
                ,""
                );
    }

    // FIXME - testAPI
    // FIXME - jmldoc and prettyprinting

    /** --help=warn output goes to the writer given to Main.execute, not System.out (#918) */
    @Test
    public void testHelpWarnToWriter() {
        var sw = new java.io.StringWriter();
        org.jmlspecs.openjml.Main.execute(new java.io.PrintWriter(sw, true), null, null,
                new String[] {"--help=warn","-sourcepath",src + "testNoErrors",src + "testNoErrors/A.java"});
        if (capture) collectSystemOutput(false);
        assertTrue("Help is missing from the writer: " + sw, sw.toString().contains("missing-measured-by"));
        assertFalse("Help went to System.out", output().contains("missing-measured-by"));
    }

    /** Debugging output can be redirected (#918) */
    @Test
    public void testDebugOutRedirect() {
        var bout = new java.io.ByteArrayOutputStream();
        org.jmlspecs.openjml.Utils.setDebugOut(new java.io.PrintStream(bout, true));
        try {
            org.jmlspecs.openjml.Utils.dumpStack("redirected");
        } finally {
            org.jmlspecs.openjml.Utils.setDebugOut(null);
        }
        if (capture) collectSystemOutput(false);
        assertTrue(bout.toString().contains("DUMP redirected"));
        assertFalse(output().contains("DUMP redirected"));
    }

    /** A -java compile does not switch off JML processing for later runs in the same JVM (#1140) */
    @Test
    public void gitbug1140_JavaThenJml() throws Exception {
        String dir = src + "testJavaThenJml";
        var out = java.nio.file.Files.createTempDirectory("javathenjml").toString();
        var sw1 = new java.io.StringWriter();
        int rc1 = org.jmlspecs.openjml.Main.execute(new java.io.PrintWriter(sw1, true), null, null,
                new String[] {"-java", "-d", out, dir + "/L.java"});
        var sw2 = new java.io.StringWriter();
        int rc2 = org.jmlspecs.openjml.Main.execute(new java.io.PrintWriter(sw2, true), null, null,
                new String[] {"--esc", "-d", out, dir + "/L.java"});
        if (capture) collectSystemOutput(false);
        assertEquals("-java: " + sw1, 0, rc1);
        assertEquals("--esc: " + sw2, 6, rc2);
        assertTrue("--esc: " + sw2, sw2.toString().contains("L.java:9: verify: The prover cannot establish an assertion (Assert)"));
    }

    /** A plain javac context in the same JVM (javax.tools, as the source launcher and jshell use)
     *  compiles Java without OpenJML's tools (#1140) */
    @Test
    public void gitbug1140_PlainJavacContext() throws Exception {
        if (capture) collectSystemOutput(false);
        String source = """
                import java.util.*;
                import java.util.function.*;
                public class P extends ArrayList<String> {
                    static <T> T id(T t) { return t; }
                    @SuppressWarnings("unchecked") @Deprecated
                    public static void main(String[] args) {
                        List<String> l = new ArrayList<>();
                        l.add(id("x"));
                        Supplier<List<String>> s = () -> l;
                        Comparator<String> c = new Comparator<>() { public int compare(String a, String b) { return 0; } };
                        System.out.println(s.get() + " " + c.compare("a", "b"));
                    }
                }
                """;
        var file = new javax.tools.SimpleJavaFileObject(java.net.URI.create("string:///P.java"),
                javax.tools.JavaFileObject.Kind.SOURCE) {
            @Override public CharSequence getCharContent(boolean ignore) { return source; }
        };
        var out = java.nio.file.Files.createTempDirectory("plainjavac");
        var diags = new java.io.StringWriter();
        var compiler = javax.tools.ToolProvider.getSystemJavaCompiler();
        boolean ok = compiler.getTask(diags, null, null, java.util.List.of("-d", out.toString()), null,
                java.util.List.of(file)).call();
        assertTrue("Compile failed: " + diags, ok);
        assertEquals("", diags.toString());
        assertTrue(java.nio.file.Files.exists(out.resolve("P.class")));
    }

    /** Runs openjml with the openjml.testFault hook set to the given fault, checking the exit code
     * and that the output (stdout or stderr, depending on where it is caught) names the Throwable (#1199) */
    void faultHelper(String fault, int expectedExitCode, String expectedText) {
        faultHelper(fault, expectedExitCode, expectedText, true, "-sourcepath", src + "testNoErrors", src + "testNoErrors/A.java");
    }

    void faultHelper(String fault, int expectedExitCode, String expectedText, boolean stack, String... args) {
        int exitCode;
        System.setProperty("openjml.testFault", fault);
        try {
            exitCode = org.jmlspecs.openjml.Main.execute(args);
        } finally {
            System.clearProperty("openjml.testFault");
            collectSystemOutput(false);
        }
        String all = output() + errorOutput();
        assertTrue(all, all.contains(expectedText));
        if (stack) assertTrue(all, all.contains("\tat ")); // a stack trace
        assertEquals(all, expectedExitCode, exitCode);
    }

    // An internal Throwable never escapes openjml: resource and I/O failures exit with SYSERR (3),
    // anything else (an internal bug) with ABNORMAL (4); the stack trace is printed (#1199)
    @Test public void testFaultInitAssert() { faultHelper("init:assert", 4, "java.lang.AssertionError: test fault"); }
    @Test public void testFaultInitSOE() { faultHelper("init:soe", 3, "java.lang.StackOverflowError: test fault"); }
    @Test public void testFaultOptionsNPE() { faultHelper("options:npe", 4, "java.lang.NullPointerException: test fault"); }
    @Test public void testFaultOptionsOOM() { faultHelper("options:oom", 3, "java.lang.OutOfMemoryError: test fault"); }
    @Test public void testFaultOptionsIO() { faultHelper("options:io", 3, "java.io.IOException: test fault"); }
    @Test public void testFaultCompileAssert() { faultHelper("compile:assert", 4, "java.lang.AssertionError: test fault"); }
    @Test public void testFaultCompileIO() { faultHelper("compile:io", 3, "java.io.IOException: test fault"); }

    /** The API entry points also return an exit code rather than letting an internal Throwable escape (#1199) */
    @Test
    public void testFaultAPI() throws Exception {
        String[] args = { "-sourcepath", src + "testNoErrors", src + "testNoErrors/A.java" };
        System.setProperty("openjml.testFault", "options:assert");
        try {
            assertEquals(4, org.openjml.IAPI.make().execute(args));
            assertEquals(4, org.openjml.IAPI.make().execute(args, null));
            System.setProperty("openjml.testFault", "options:soe");
            assertEquals(3, org.openjml.IAPI.make().execute(args));
        } finally {
            System.clearProperty("openjml.testFault");
            collectSystemOutput(false);
        }
        assertTrue(errorOutput(), errorOutput().contains("java.lang.AssertionError: test fault"));
    }

    /** An internal failure while proving one method is reported and ESC goes on, but the exit code is
     * ABNORMAL (an internal bug) or SYSERR (resources), not ERROR (#1199) */
    void proveFaultHelper(String fault, int expectedExitCode, String expectedText) throws Exception {
        var dir = java.nio.file.Files.createTempDirectory("fault1199");
        var file = dir.resolve("F.java");
        java.nio.file.Files.writeString(file, "public class F { public void m() {} }\n");
        faultHelper(fault, expectedExitCode, expectedText, false, "--esc", file.toString());
    }

    @Test public void testFaultProveAssert() throws Exception { proveFaultHelper("prove:assert", 4, "Prover aborted with exception: java.lang.AssertionError: test fault"); }
    @Test public void testFaultProveSOE() throws Exception { proveFaultHelper("prove:soe", 3, "Prover aborted because it ran out of resources or an I/O operation failed: java.lang.StackOverflowError: test fault"); }

    /** A failure to initialize the API is reported and thrown to the caller; the JVM does not exit (#1199) */
    @Test
    public void testFaultAPIInit() {
        System.setProperty("openjml.testFault", "apiinit:assert");
        try {
            org.openjml.IAPI.make();
            fail("expected an IllegalStateException");
        } catch (IllegalStateException e) {
            assertTrue(e.getCause() instanceof AssertionError);
        } finally {
            System.clearProperty("openjml.testFault");
            collectSystemOutput(false);
        }
        assertTrue(output(), output().contains("OpenJML initialization failed: java.lang.AssertionError: test fault"));
    }

    @Test
    public void messageKeysUnique() throws Exception {
        // A key defined twice silently keeps only the later text (#1231)
        collectSystemOutput(false);
        var file = java.nio.file.Path.of(repo,
                "OpenJMLsrc/src/jdk.compiler/share/classes/org/jmlspecs/openjml/messages.properties");
        var seen = new java.util.HashSet<String>();
        var dups = new java.util.TreeSet<String>();
        for (String line : java.nio.file.Files.readAllLines(file)) {
            // Keys start in column 0; continuation lines are indented
            int eq = line.indexOf('=');
            if (eq <= 0 || line.startsWith("#") || Character.isWhitespace(line.charAt(0))) continue;
            String key = line.substring(0, eq).trim();
            if (!seen.add(key)) dups.add(key);
        }
        assertTrue("duplicate keys: " + dups, dups.isEmpty());
    }
}
