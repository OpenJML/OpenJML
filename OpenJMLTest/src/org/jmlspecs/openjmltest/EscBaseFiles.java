package org.jmlspecs.openjmltest;

import static org.junit.Assert.*;

import java.io.File;
import java.io.PrintWriter;
import java.util.Arrays;
import java.util.ArrayList;
import java.util.LinkedList;
import java.util.Collection;
import java.util.concurrent.TimeUnit;
import java.util.stream.Stream;

import javax.tools.JavaFileObject;

import org.jmlspecs.openjmltest.OutputCompare.*;
import org.junit.Rule;
import org.junit.rules.TestName;
import org.junit.rules.Timeout;
import org.junit.runners.Parameterized.Parameters;

import com.sun.tools.javac.util.List;

/** This is a superclass for all testcases whose individual tests consist of running esc on a folder of files,
 *  comparing the test output to expected text in an 'expected' file.
 */
public abstract class EscBaseFiles extends EscBase {

    /** If set, the verification messages within each method's proof are compared without regard to their order,
     * which depends on the order in which the solver finds failed assertions. */
    protected boolean sortVerifyMessages = false;

    /** True for a line that is not part of a verification message: proof progress, a summary, or another
     * kind of diagnostic. Any other line after a 'verify:' line (its source echo, caret, or a continuation) belongs
     * to that message; an echoed source line can start with anything, e.g. the end of a comment. */
    static boolean endsRun(String line) {
        return line.isEmpty() || line.matches("(Starting proof|Completed proof|Completed proving|Proving methods|Feasibility check|Note: |\\d+ verification failure).*")
                || line.contains(": error: ") || line.contains(": warning: ") || line.startsWith("error: ") || line.startsWith("warning: ");
    }

    /** Sorts each run of verification messages (a 'verify:' line with its continuation lines) in the output */
    static String sortVerifyMessages(String text) {
        var out = new StringBuilder();
        var units = new ArrayList<String>();
        StringBuilder unit = null;
        for (String line: text.split("\n", -1)) {
            boolean cont = line.contains(": verify: Associated declaration") || line.contains(": verify: Precondition conjunct");
            if (line.contains(": verify: ") && !cont) {
                if (unit != null) units.add(unit.toString());
                unit = new StringBuilder(line).append('\n');
            } else if (unit != null && (cont || !endsRun(line))) {
                unit.append(line).append('\n');
            } else {
                if (unit != null) units.add(unit.toString());
                unit = null;
                units.sort(null);
                units.forEach(out::append);
                units.clear();
                out.append(line).append('\n');
            }
        }
        if (unit != null) units.add(unit.toString());
        units.sort(null);
        units.forEach(out::append);
        return out.substring(0, Math.max(0, out.length() - 1));
    }

    /** options is a comma- or space-separated list of options to be added */
    public EscBaseFiles() {
        super();
    }
    
    /** options is a comma- or space-separated list of options to be added */
    public EscBaseFiles(String options, String solver) {
        super(options, solver);
    }
    // FIXME - the options set in the above constructor are not used
    

    @Override
    public void setUp() throws Exception {
        super.setUp();
        expectedExit = -1;
    }
    
    /** Sets a common initial set of options for these file-based tests */
    public java.util.List<String> collectArgs(String sourceDirOrFilename, String outDir, String ... opts) {
        new File(outDir).mkdirs();
        java.util.List<String> args = new LinkedList<String>();
        args.add("-g");
        args.add("--esc");
        args.add("-jmltesting");
        args.add("--progress");
        args.add("--timeout=300");
        args.add("--no-warn=implicit-everything"); // Because too many tests would issue warnings if enabled
        if (!new File(sourceDirOrFilename).isFile()) args.add("--dir");
        args.add(sourceDirOrFilename);
        if (solver != null) args.add("--prover="+solver);
        for (String o: opts) if (!o.isEmpty()) args.add(o); // "" stands for an option left out
        return args;
    }

    
    /** Put here any test-specific additions to the class path */
    protected String cpathAddition = "";


    
    
    /** runs a test in the folder with the given name, with the classpath set to that folder,
     * placing the output in an 'actual' file in that same folder
     * and comparing to one or more 'expected' files in that folder; the additional arguments are test-specific 
     * openjml options, which are appended to those set in 'collectArgs'
     * @param testDirname
     * @param opts
     */
    public void helpEscName(String testDirname, String ... opts) {
        String d = "test/" + testDirname;
        String[] firstopts = new String[]{
                "-classpath", d 
                ,"--check-feasibility=precondition,reachable,exit,spec"
                ,"--spec-math=bigint"
        };
        String[] newopts = new String[opts.length+firstopts.length];
        System.arraycopy(firstopts,0,newopts,0,firstopts.length);
        System.arraycopy(opts,0,newopts,firstopts.length,opts.length);
        helpEscFile(d,d,newopts);
    }
    
    /** Executes a test in which (1) the name of the calling method is the name of the test and
     * also the name of the test directory, (2) the classpath is that same directory, (3) all the
     * .java files in that directory are processed, (4) any base options in collectArgs() and added
     * here in helpTG and supplemented by any arguments to helpTG.
     * @param opts
     */
    public void helpEscSimple(String ... opts) {
        helpEscName(getTestName(), opts);
    }

    /** Runs an --esc test on the files in folder 'sourceDirName', putting the actual output
     * in folder 'outDir' and comparing with expected files also in 'outDir'.
     * Default options are setup in setupForFiles().  The options in 'opts' are appended to them. 
     * @param sourceDirname
     * @param outDir
     * @param opts
     */
    public void helpEscFile(String sourceDirname, String outDir, String ... opts) {
        escOnFiles(sourceDirname,outDir,opts);
    }

    /** runs a test whose source material is in the JMLDemo repo */ 
    public void helpDemoFile(String testFilename, String outdir, String ... opts) {
        int k = testFilename.lastIndexOf('/');
        String file = OpenJMLDemoPath + "/src/openjml/" + testFilename;
        String dir = OpenJMLDemoPath + "/src/openjml/" + testFilename.substring(0,k);
        String[] newopts = new String[opts.length+2];
        newopts[0] = "-classpath";
        newopts[1] = dir;
        System.arraycopy(opts,0,newopts,2,opts.length);
        helpEscFile(file,"test/" + outdir,newopts);
    }

    /** runs a test whose source material is in the JMLDemo repo */ 
    public void helpDemo(String testDirname, String outdir, String ... opts) {
        String d = OpenJMLDemoPath + "/src/openjml/" + testDirname;
        String[] newopts = new String[opts.length+2];
        newopts[0] = "-classpath";
        newopts[1] = d;
        System.arraycopy(opts,0,newopts,2,opts.length);
        helpEscFile(d,"test/" + outdir,newopts);
    }

    /** Whether an expected file's solver tag applies to the prover: the tag is the prover's name, or a prefix of it
     *  that ends before a '-' or '.' (z3 and z3-4.3 apply to z3-4.3.1; z3-4.1 does not apply to z3-4.10.2) */
    static boolean solverTagMatches(String prover, String tag) {
        return prover.equals(tag) || prover.startsWith(tag + "-") || prover.startsWith(tag + ".");
    }

    /** Runs an --esc test on the file named in 'sourceDirOrFileName' (or if it is a folder, all the files in that folder), 
     * putting the actual output in folder 'outDir' and comparing with expected files also in 'outDir'.
     * Default options are setup in 'collectArgs'.  The options in 'opts' are appended to them. 
     * **/
    public void escOnFiles(String sourceDirname, String outDir, String ... opts) {
        boolean print = false;
        String actCompile = outDir + "/actual";
        new File(actCompile).delete();
        try (PrintWriter pw = new PrintWriter(actCompile)) {
            java.util.List<String> args = collectArgs(sourceDirname, outDir, opts);

            //this.out.println("ARGS " + args);
            int ex = org.jmlspecs.openjml.Main.execute(pw,null,null,args.toArray(new String[args.size()]));

            String diffs = null;
            // An expected file may be solver-specific: 'expected<suffix>.<solver>' (e.g. expected.cvc5) is
            // considered only when the prover in use is <solver> or a version of it (see solverTagMatches), so a
            // solver-specific file (expected.z3-4.3), a solver-family file (expected.z3) and a generic file (expected)
            // can all apply. As in jSMTLIB's SMTTests, a trailing '.bad' marks output that is wrong because of that
            // solver (e.g. a proof an old version cannot find) and a trailing '.lenient' output that differs only because
            // the solver accepts behavior beyond the standard; both are matched the same way.
            String prover = solver != null ? solver : org.jmlspecs.openjml.JmlOption.PROVER.defaultValue().toString();
            var files = new File(outDir).list((f,s)->s.startsWith("expected") && !s.endsWith("-compile") && !s.endsWith(("-run"))
                                                    && (s.indexOf('.') < 0
                                                        || solverTagMatches(prover, s.substring(s.indexOf('.')+1).replaceFirst("\\.(bad|lenient)$", ""))));
            assertTrue("There are no expected output files in " + outDir, 0 != files.length);
            if (sortVerifyMessages) {
                pw.flush();
                var act = java.nio.file.Path.of(actCompile);
                java.nio.file.Files.writeString(act, sortVerifyMessages(java.nio.file.Files.readString(act)));
            }
            for (String name: files) {
                String expectedFile = outDir + "/" + name;
                if (sortVerifyMessages) {
                    var sorted = java.nio.file.Path.of(outDir, "sorted-" + name);
                    java.nio.file.Files.writeString(sorted,
                            sortVerifyMessages(java.nio.file.Files.readString(java.nio.file.Path.of(expectedFile))));
                    diffs = outputCompare.compareFiles(sorted.toString(), actCompile);
                    sorted.toFile().delete();
                } else {
                    diffs = outputCompare.compareFiles(expectedFile, actCompile);
                }
                if (diffs == null) {
                    if (files.length != 1) this.out.println("Matched: " + name);
                    new File(actCompile).delete();
                    // The expected exit code follows from the summary line of the expected output
                    // (in Java, not grep, so that this works where there is no /bin/bash, e.g. Windows)
                    if (expectedExit == -1) {
                        var lines = java.nio.file.Files.readAllLines(java.nio.file.Path.of(expectedFile));
                        if (lines.stream().anyMatch(l -> l.matches("[0-9]* errors?"))) expectedExit = 1;
                        else if (lines.stream().anyMatch(l -> l.matches("[0-9]* verification failures?"))) expectedExit = 6;
                    }
                    if (expectedExit == -1) {
                        expectedExit = 0;
                    }
                    break;
                }
            }
            if (diffs != null) {
                this.out.println("TEST DIFFERENCES: " + actCompile);
                // The output can be voluminous, partly because the comparison algorithm is not smart, so we just truncate it
                // at an arbitrary length
                this.out.println(diffs.substring(0, Math.min(500, diffs.length())));
                fail("Files differ"); // Does not return, so appears to be not covered by Jacoco
            }
            
            if (expectedExit != -1) {
                assertEquals("Compile ended with unexpected exit code:", expectedExit, ex);
            }

        } catch (Exception e) {
            e.printStackTrace(this.out);
            fail("Exception thrown while processing test: " + e);
        } catch (AssertionError e) {
            throw e; // These exceptions come from test failures and signal the JUnit infrastructure of the failure
        }
    }

}
