package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.assertTrue;

import java.io.File;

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

    /** testspecs holds only group folders and the README (and perhaps macOS Finder's .DS_Store, which git ignores) */
    @Test
    public void onlyGroupFolders() {
        for (File f: new File(SpecsFolders.testdir).listFiles()) {
            if (f.getName().equals(".DS_Store")) continue;
            assertTrue("unexpected file in testspecs: " + f.getName(), f.isDirectory() || f.getName().equals("README"));
        }
    }
}
