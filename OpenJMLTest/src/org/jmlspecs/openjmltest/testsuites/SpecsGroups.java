package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.io.File;

import org.jmlspecs.openjmltest.EscBaseFiles;
import org.jmlspecs.openjmltest.JmlTestSuite;
import org.jmlspecs.openjmltest.SpecsEscBase;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.Test;

/** Checks the layout of testspecs (see SpecsFolders), so that no client test goes unrun */
public class SpecsGroups extends JmlTestSuite {

    /** Every group folder has its SpecsEsc suite */
    @Test
    public void everyGroupHasSuite() throws Exception {
        for (File g: SpecsFolders.groups()) {
            String suite = "org.jmlspecs.openjmltest.testsuites." + SpecsFolders.suiteName(g.getName());
            Class<?> c = null;
            try { c = Class.forName(suite); } catch (ClassNotFoundException e) { /* reported below */ }
            assertTrue("testspecs/" + g.getName() + " has no ESC suite " + suite, c != null && SpecsEscBase.class.isAssignableFrom(c));
        }
    }

    /** SpecsVerify runs the class folders that have an 'expected-verify' file, so a folder with any other *-verify file
     * must have one too */
    @Test
    public void verifyFoldersHaveExpected() {
        for (String[] c: SpecsFolders.foldersWith(nm -> nm.endsWith("-verify") && !nm.startsWith("actual"), null)) {
            String path = SpecsFolders.path(c[0]);
            assertTrue(path + " has a *-verify file but no expected-verify, so SpecsVerify does not run it",
                    new File(path, "expected-verify").isFile());
        }
    }

    /** The suites that share a class folder do not take each other's expected files as their own */
    @Test
    public void expectedFilesAreSeparate() {
        for (String f: new String[]{ "expected", "expected2", "expected.cvc5" }) {
            assertTrue(f, EscBaseFiles.isExpectedFile(f, ""));
            assertFalse(f, EscBaseFiles.isExpectedFile(f, "-verify"));
        }
        for (String f: new String[]{ "expected-verify", "expected-verify2", "expected-verify.cvc5" }) {
            assertFalse(f, EscBaseFiles.isExpectedFile(f, ""));
            assertTrue(f, EscBaseFiles.isExpectedFile(f, "-verify"));
        }
        for (String f: new String[]{ "expected-compile", "expected-run", "expected-check" }) {
            assertFalse(f, EscBaseFiles.isExpectedFile(f, ""));
            assertFalse(f, EscBaseFiles.isExpectedFile(f, "-verify"));
        }
    }

    /** The parts in which runpar runs a suite have each of its tests exactly once */
    @Test
    public void partsAreComplete() {
        var all = SpecsFolders.testFolders("lang");
        for (int n: new int[]{ 1, 3, 4, all.size(), all.size() + 1 }) {
            var names = new java.util.ArrayList<String>();
            for (int k = 1; k <= n; k++) for (String[] t: SpecsFolders.part(all, "expected", k + "/" + n)) names.add(t[0]);
            names.sort(null);
            org.junit.Assert.assertEquals(all.stream().map(t -> t[0]).toList(), names);
        }
    }

    /** testspecs holds only group folders and the README (and perhaps macOS Finder's .DS_Store, which git ignores) */
    @Test
    public void onlyGroupFolders() {
        for (File f: new File(SpecsFolders.testdir).listFiles()) {
            if (f.getName().equals(".DS_Store")) continue;
            assertTrue("unexpected file in testspecs: " + f.getName(), f.isDirectory() || f.getName().equals("README"));
        }
    }
}
