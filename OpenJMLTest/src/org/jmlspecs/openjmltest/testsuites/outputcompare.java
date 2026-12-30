package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

import java.nio.file.*;

import org.jmlspecs.openjmltest.*;
import org.junit.*;

/** Tests of the test harness: '*' as the line number of a library spec location in expected output (Issue #1453),
 * and reading the output of RAC programs (#1485) */
public class outputcompare extends JmlTestSuite {

    static final String LIST = "$SPECS/java/util/List.jml:";

    /** Whether the expected text matches the actual text, both written with $SPECS */
    static boolean matches(String expected, String actual) {
        String exp = doReplacements(expected).replace('\\','/');
        String act = doReplacements(actual).replace('\\','/');
        return OutputCompare.fillSpecsLines(exp, act).equals(act);
    }

    @Test
    public void anyLine() {
        assertTrue(matches(LIST + "*: verify: Associated declaration: A.java:9:", LIST + "188: verify: Associated declaration: A.java:9:"));
        assertTrue(matches("A.java:9: verify: X (Precondition: " + LIST + "*:) in m", "A.java:9: verify: X (Precondition: " + LIST + "7:) in m"));
    }

    @Test
    public void severalLocations() {
        assertTrue(matches(LIST + "*: " + LIST + "*:", LIST + "1: " + LIST + "2:"));
        assertTrue(matches(LIST + "*: " + LIST + "2:", LIST + "1: " + LIST + "2:"));
        assertFalse(matches(LIST + "*: " + LIST + "3:", LIST + "1: " + LIST + "2:"));
    }

    @Test
    public void restIsExact() {
        assertFalse(matches(LIST + "*: a", LIST + "188: b"));
        assertFalse(matches(LIST + "*: a", LIST + "x: a"));
        assertFalse(matches(LIST + "*: a", "$SPECS/java/util/Map.jml:188: a"));
        assertFalse(matches(LIST + "187: a", LIST + "188: a"));
        assertTrue(matches(LIST + "188: a", LIST + "188: a"));
    }

    /** Only library specs may have '*' */
    @Test
    public void otherFiles() {
        assertFalse(matches("test/x/A.jml:*: a", "test/x/A.jml:5: a"));
        assertFalse(matches("A.java:*: a", "A.java:5: a"));
    }

    @Test
    public void files() throws Exception {
        Path exp = Files.createTempFile("outputcompare", ".exp");
        Path act = Files.createTempFile("outputcompare", ".act");
        try {
            String actual = doReplacements(LIST + "188: a\n  text\n");
            Files.writeString(act, actual);
            Files.writeString(exp, LIST + "*: a\n  text\n");
            assertNull(outputCompare.compareFiles(exp.toString(), act.toString()));
            assertNull(outputCompare.compareText(exp.toString(), actual));
            Files.writeString(exp, LIST + "*: a\n  other\n");
            assertNotNull(outputCompare.compareFiles(exp.toString(), act.toString()));
            assertNotNull(outputCompare.compareText(exp.toString(), actual));
        } finally {
            Files.delete(exp);
            Files.delete(act);
        }
    }

    /** The output of a RAC program is read to its end, also if the program ends before that (#1485) */
    @Test
    public void slowOutput() {
        var slow = new java.io.InputStream() {
            int n = 0;
            @Override
            public int read() {
                if (n == 5) return -1;
                try {
                    Thread.sleep(50);
                } catch (InterruptedException e) {
                    return -1;
                }
                return 'a' + n++;
            }
        };
        var gobbler = new StreamGobbler(slow);
        gobbler.start();
        assertEquals("abcde", gobbler.input());
    }
}
