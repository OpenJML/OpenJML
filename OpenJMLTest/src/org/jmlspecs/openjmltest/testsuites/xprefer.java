package org.jmlspecs.openjmltest.testsuites;

import java.io.File;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;

import org.jmlspecs.openjml.Main;
import org.jmlspecs.openjmltest.EscBaseFiles;
import org.junit.AfterClass;
import org.junit.Assert;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** -Xprefer:newer and -Xprefer:source, in JML (--check) and -java modes (#1150): the scenarios of the former
 * script test test/prefer1/run, run in-process.
 * <P>
 * test/prefer1/A.java declares field h and test/prefer1/src/A.java field g; Test.java uses both, so the
 * error a compilation reports tells which A it used. test/prefer1/A.class, compiled from src/A.java,
 * is newer than test/prefer1/A.java. Each scenario's expected output is in test/prefer1/(scenario name).
 * Running the compilations in one JVM also checks that -Xprefer is not cached across compilations.
 * <P>
 * -java compilations write class files, even of the error-free classes of a compilation with errors, so they
 * go to a scratch folder; otherwise they would replace A.class.
 */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class xprefer extends EscBaseFiles {

    static final String DIR = "test/prefer1/";

    static boolean classFileBuilt = false;

    static String scratch;

    /** Compiles src/A.java into test/prefer1/A.class (not committed) and makes it newer than A.java. */
    static synchronized void buildClassFile() throws Exception {
        if (classFileBuilt) return;
        File classFile = new File(DIR + "A.class");
        classFile.delete();
        StringWriter sw = new StringWriter();
        int ex = Main.execute(new PrintWriter(sw), "--compile", "-d", DIR, DIR + "src/A.java");
        if (ex != 0 || !classFile.exists()) Assert.fail("Compiling " + DIR + "src/A.java failed:\n" + sw);
        long source = new File(DIR + "A.java").lastModified();
        if (classFile.lastModified() <= source) classFile.setLastModified(source + 10000);
        scratch = Files.createTempDirectory("xprefer").toString();
        classFileBuilt = true;
    }

    @AfterClass
    public static void deleteScratch() {
        if (scratch == null) return;
        for (File f: new File(scratch).listFiles()) f.delete();
        new File(scratch).delete();
    }

    @Override
    public void setUp() throws Exception {
        super.setUp();
        buildClassFile();
    }

    /** Runs --check on test/prefer1/Test.java with the given options, comparing with the scenario's expected output. */
    void check(String... opts) {
        List<String> a = new ArrayList<>(List.of("--check"));
        a.addAll(List.of(opts));
        helpEscFile(DIR + "Test.java", DIR + getTestName(), a.toArray(new String[0]));
    }

    /** Runs a -java compilation of test/prefer1/Test.java with the given options, writing the output to the
     * scenario's 'actual' file and comparing it with its 'expected' file. -java mode writes to System.out/err. */
    void java(String... opts) throws Exception {
        String outDir = DIR + getTestName();
        List<String> a = new ArrayList<>(List.of("-java", "-d", scratch));
        a.addAll(List.of(opts));
        a.add(DIR + "Test.java");
        StringWriter sw = new StringWriter();
        int ex;
        collectSystemOutput(true);
        try {
            ex = Main.execute(new PrintWriter(sw), a.toArray(new String[0]));
        } finally {
            collectSystemOutput(false);
        }
        String actualFile = outDir + "/actual";
        Files.writeString(new File(actualFile).toPath(),
                (sw.toString() + output() + errorOutput()).replace("\r", "").replace('\\', '/'));
        String diffs = outputCompare.compareFiles(outDir + "/expected", actualFile);
        if (diffs != null) Assert.fail("Files differ: " + actualFile + "\n" + diffs.substring(0, Math.min(500, diffs.length())));
        new File(actualFile).delete();
        Assert.assertEquals(1, ex);
    }

    // -java mode

    @Test public void java1SrcA() throws Exception { java("-cp", DIR, DIR + "src/A.java"); }

    @Test public void java2A() throws Exception { java("-cp", DIR, DIR + "A.java"); }

    @Test public void java3Newer() throws Exception { java("-cp", DIR, "-Xprefer:newer"); }

    @Test public void java4Source() throws Exception { java("-cp", DIR, "-Xprefer:source"); }

    // JML mode

    @Test public void jml1SrcA() { check(DIR + "src/A.java"); }

    @Test public void jml2A() { check(DIR + "A.java"); }

    @Test public void jml3Newer() { check("-cp", DIR, "-Xprefer:newer"); }

    @Test public void jml4Source() { check("-cp", DIR, "-Xprefer:source"); }

    // Back to newer after source, in the same JVM
    @Test public void jml5Newer() { check("-cp", DIR, "-Xprefer:newer"); }
}
