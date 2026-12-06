package org.jmlspecs.openjmltest.testsuites;

import java.io.File;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;

import org.jmlspecs.openjml.Main;
import org.jmlspecs.openjmltest.JmlTestSuite;
import org.junit.AfterClass;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

/** -Xprefer:newer and -Xprefer:source, in JML and -java modes (#1150).
 * <P>
 * test/prefer1/A.java declares field h and test/prefer1/src/A.java field g; Test.java uses both, so the
 * error a compilation reports tells which A it used. test/prefer1/A.class, compiled from src/A.java,
 * is newer than test/prefer1/A.java. The compilations run in one JVM with different -Xprefer values,
 * which separate launches could not check (ClassFinder once cached -Xprefer across compilations).
 * <P>
 * Each compilation writes its class files to a scratch folder: a compilation with errors still writes
 * those of its error-free classes, which next to A.java would replace A.class.
 */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class xprefer extends JmlTestSuite {

    static final String DIR = "test/prefer1/";

    /** The output when A is test/prefer1/src/A.java or the A.class compiled from it */
    static final String USED_SRC_A = """
            test/prefer1/Test.java:6: error: cannot find symbol
                a.h = 0;
                 ^
              symbol:   variable h
              location: variable a of type A
            1 error
            """;

    /** The output when A is test/prefer1/A.java */
    static final String USED_A = """
            test/prefer1/Test.java:5: error: cannot find symbol
                a.g = 0;
                 ^
              symbol:   variable g
              location: variable a of type A
            1 error
            """;

    static boolean classFileBuilt = false;

    static String scratch;

    /** Compiles src/A.java into test/prefer1/A.class (not committed) and makes it newer than A.java. */
    static synchronized void buildClassFile() {
        if (classFileBuilt) return;
        File classFile = new File(DIR + "A.class");
        classFile.delete();
        StringWriter sw = new StringWriter();
        int ex = Main.execute(new PrintWriter(sw), "--compile", "-d", DIR, DIR + "src/A.java");
        if (ex != 0 || !classFile.exists()) Assert.fail("Compiling " + DIR + "src/A.java failed:\n" + sw);
        long source = new File(DIR + "A.java").lastModified();
        if (classFile.lastModified() <= source) classFile.setLastModified(source + 10000);
        try {
            scratch = Files.createTempDirectory("xprefer").toString();
        } catch (java.io.IOException e) {
            Assert.fail(e.toString());
        }
        classFileBuilt = true;
    }

    @AfterClass
    public static void deleteScratch() {
        if (scratch == null) return;
        for (File f: new File(scratch).listFiles()) f.delete();
        new File(scratch).delete();
    }

    @Before
    public void setUp() throws Exception {
        super.setUp();
        buildClassFile();
    }

    /** Runs one compilation, with class files going to the scratch folder; -java mode writes to System.out/err. */
    void check(String expected, String... args) {
        List<String> a = new ArrayList<>(List.of(args));
        a.addAll(List.of("-d", scratch));
        StringWriter sw = new StringWriter();
        int ex;
        collectSystemOutput(true);
        try {
            ex = Main.execute(new PrintWriter(sw), a.toArray(new String[0]));
        } finally {
            collectSystemOutput(false);
        }
        String actual = (sw.toString() + output() + errorOutput()).replace("\r", "").replace('\\', '/');
        Assert.assertEquals(expected, actual);
        Assert.assertEquals(1, ex);
    }

    // -java mode

    @Test public void java1SrcA() { check(USED_SRC_A, "-java", "-cp", DIR, DIR + "src/A.java", DIR + "Test.java"); }

    @Test public void java2A() { check(USED_A, "-java", "-cp", DIR, DIR + "A.java", DIR + "Test.java"); }

    @Test public void java3Newer() { check(USED_SRC_A, "-java", "-cp", DIR, "-Xprefer:newer", DIR + "Test.java"); }

    @Test public void java4Source() { check(USED_A, "-java", "-cp", DIR, "-Xprefer:source", DIR + "Test.java"); }

    // JML mode

    @Test public void jml1SrcA() { check(USED_SRC_A, "--compile", DIR + "src/A.java", DIR + "Test.java"); }

    @Test public void jml2A() { check(USED_A, DIR + "A.java", DIR + "Test.java"); }

    @Test public void jml3Newer() { check(USED_SRC_A, "-cp", DIR, "-Xprefer:newer", DIR + "Test.java"); }

    @Test public void jml4Source() { check(USED_A, "-cp", DIR, "-Xprefer:source", DIR + "Test.java"); }

    // Back to newer after source, in the same JVM
    @Test public void jml5Newer() { check(USED_SRC_A, "-cp", DIR, "-Xprefer:newer", DIR + "Test.java"); }
}
