package org.jmlspecs.openjmltest;

import java.io.File;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.function.Predicate;

/** The layout of OpenJMLTest/testspecs: testspecs/[group]/[class folder]/, where the class folder is the
 * fully-qualified class name with '.' replaced by '-'. Each group folder has its own ESC suite, SpecsEsc[Group]
 * (testspecs/lang -> SpecsEscLang); class folders may be moved freely among the groups. A class folder may hold the
 * class's client test program (Test*.java, used by the SpecsEsc* suites and SpecsRac), SpecsBase's files
 * ('declared', 'expected-check') and SpecsVerify's ('expected-verify', 'options-verify', 'skip-verify'). Paths are relative to OpenJMLTest, the tests' working directory. */
public class SpecsFolders {

    public static final String testdir = "testspecs";

    /** The group in which SpecsBase creates the folder of a class that has none */
    public static final String defaultGroup = "other";

    /** The group folders */
    public static File[] groups() {
        return new File(testdir).listFiles(File::isDirectory);
    }

    /** The class folder with the given name, in whichever group holds it, or null if there is none */
    public static String find(String name) {
        for (File g: groups()) {
            if (new File(g, name).isDirectory()) return testdir + "/" + g.getName() + "/" + name;
        }
        return null;
    }

    /** The class folder with the given name, which must exist */
    public static String path(String name) {
        String p = find(name);
        if (p == null) throw new IllegalArgumentException("No class folder " + name + " in " + testdir);
        return p;
    }

    /** The class folder of a fully-qualified class name: the existing one, else where SpecsBase would create it */
    public static String folder(String fqClass) {
        String name = fqClass.replace('.', '-');
        String p = find(name);
        return p != null ? p : testdir + "/" + defaultGroup + "/" + name;
    }

    /** The names of the class folders holding a client test program in the given group, or in all groups if
     * 'group' is null, sorted, each as a 1-element test parameter */
    public static List<String[]> testFolders(String group) {
        return foldersWith(nm -> nm.startsWith("Test") && nm.endsWith(".java"), group);
    }

    /** The names of the class folders holding a file whose name satisfies 'fileName', in the given group, or in all
     * groups if 'group' is null, sorted, each as a 1-element test parameter */
    public static List<String[]> foldersWith(Predicate<String> fileName, String group) {
        var data = new ArrayList<String[]>();
        for (File g: groups()) {
            if (group != null && !g.getName().equals(group)) continue;
            for (File c: g.listFiles(File::isDirectory)) {
                String[] tests = c.list((d, nm) -> fileName.test(nm));
                if (tests != null && tests.length > 0) data.add(new String[]{ c.getName() });
            }
        }
        data.sort((t1, t2) -> t1[0].compareTo(t2[0]));
        return data;
    }

    /** The environment variable with which unittests/runpar runs a long suite in parts, in several JVMs at once */
    public static final String partVariable = "TESTPART";

    /** The tests that this JVM is to run: part k of n if the environment has TESTPART=k/n (1 <= k <= n), else all.
     * 'expected' is the name of the tests' golden file */
    public static List<String[]> part(List<String[]> tests, String expected) {
        String part = System.getenv(partVariable);
        return part == null || part.isEmpty() ? tests : part(tests, expected, part);
    }

    /** Part k of n, for part "k/n". The parts are balanced by the number of proofs in the tests' golden files, which
     * is the best available estimate of their run times: each test, in order of decreasing size, goes to the part
     * that is smallest so far. */
    public static List<String[]> part(List<String[]> tests, String expected, String part) {
        if (!part.matches("[1-9][0-9]*/[1-9][0-9]*")) throw new IllegalArgumentException("Bad " + partVariable + ": " + part);
        String[] kn = part.split("/");
        int k = Integer.parseInt(kn[0]), n = Integer.parseInt(kn[1]);
        if (k > n) throw new IllegalArgumentException("Bad " + partVariable + ": " + part);
        var sizes = new HashMap<String, Integer>();
        for (String[] t: tests) sizes.put(t[0], 1 + numberOfProofs(Path.of(path(t[0]), expected)));
        var sorted = new ArrayList<>(tests);
        sorted.sort(Comparator.<String[]>comparingInt(t -> -sizes.get(t[0])).thenComparing(t -> t[0]));
        int[] total = new int[n];
        var result = new ArrayList<String[]>();
        for (String[] t: sorted) {
            int smallest = 0;
            for (int i = 1; i < n; i++) if (total[i] < total[smallest]) smallest = i;
            total[smallest] += sizes.get(t[0]);
            if (smallest == k - 1) result.add(t);
        }
        result.sort((t1, t2) -> t1[0].compareTo(t2[0]));
        return result;
    }

    /** The number of proofs reported in a golden file; 0 if there is no such file */
    private static int numberOfProofs(Path golden) {
        if (!Files.exists(golden)) return 0;
        try (var lines = Files.lines(golden)) {
            return (int)lines.filter(line -> line.startsWith("Completed proof ")).count();
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    /** The name of the ESC suite of a group: SpecsEsc followed by the group name, capitalized */
    public static String suiteName(String group) {
        return "SpecsEsc" + Character.toUpperCase(group.charAt(0)) + group.substring(1);
    }
}
