package org.jmlspecs.openjmltest;

import org.junit.Test;

/** Runs openjml --esc on the client test program of a library class, in its class folder (see SpecsFolders):
 * a .java file that exercises the class's functionality and is meant to be proved from the class's JML
 * specifications. The expected output is the file 'expected' in that folder.
 *
 * Each group folder of testspecs has its own suite (SpecsEscLang for testspecs/lang, ...), so that runpar can run
 * them in parallel. A test's parameter, and name, is its class folder name. */
public abstract class SpecsEscBase extends EscBaseFiles {

    /*@ non_null*/
    private String foldername, classFolder;

    /** @param group the group folder of the suite
     *  @param foldername the class folder, in that group */
    protected SpecsEscBase(String group, String foldername) {
        super("", null);
        this.foldername = foldername;
        this.classFolder = SpecsFolders.testdir + "/" + group + "/" + foldername;
    }

    @Override @org.junit.Before
    public void setUp() throws Exception {
        super.setUp();
        expectedExit = -1; // -1 means use default: some message==>1, no messages=>0
    }

    @Test
    public void testSpecificationFile() {
        if (!new java.io.File(classFolder).isDirectory()) { // e.g. a test named with an old suite after a move
            String p = SpecsFolders.find(foldername);
            org.junit.Assert.fail("No class folder " + classFolder + (p == null ? "" : "; it is in " + p + ", run by "
                    + SpecsFolders.suiteName(p.split("/")[1])));
        }
        String subdir = JmlTestSuite.repo + "/OpenJMLTest/" + classFolder;
        // Note that escOnFiles contributes its own options. The exclusion pattern matches only the top-level test
        // class's constructor, so constructors of nested classes (e.g. subclasses of the class under test) are proved.
        escOnFiles(subdir,subdir,"--exclude=main;Test(\\w*)\\.Test\\1","--no-show-skipped","--check-feasibility=return");
    }
}
