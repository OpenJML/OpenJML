package org.jmlspecs.openjmltest;

import java.io.File;
import java.util.ArrayList;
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

    /** The name of the ESC suite of a group: SpecsEsc followed by the group name, capitalized */
    public static String suiteName(String group) {
        return "SpecsEsc" + Character.toUpperCase(group.charAt(0)) + group.substring(1);
    }
}
