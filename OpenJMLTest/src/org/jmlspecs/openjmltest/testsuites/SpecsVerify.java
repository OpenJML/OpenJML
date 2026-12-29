package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.assertTrue;

import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;

import org.jmlspecs.openjmltest.EscBaseFiles;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.Assume;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** Verifies JDK library implementations (the java.base sources in OpenJMLsrc, which are what OpenJML's JDK is
 * built from) against their specifications in Specs. The classes verified are those whose class folder in
 * OpenJMLTest/testspecs (see SpecsFolders) has an 'expected-verify' file, the golden ESC output; a mismatch is
 * written to 'actual-verify'.
 * An optional 'options-verify' file gives extra ESC options, one per line (e.g. a --method selection for a large
 * class); lines starting with '#' are comments.
 * An optional 'skip-verify' file excludes a class known not to work yet: it holds the reason, and the test is reported
 * as skipped, not run.
 * SpecsBase checks that the .jml declares and specifies the members of the class.
 * Implementation-level annotations (loop invariants etc.) belong in the java.base source itself.
 *
 * The source file is checked in place, as part of java.base, by patching java.base with the file's own package
 * folder. javac reads a patch folder as a source path for the module, so patching with the whole source tree
 * would compile every java.base source the class refers to; from the package folder, implicit lookups
 * (folder/java/lang/X.java) find nothing and all other classes come from the built JDK.
 */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class SpecsVerify extends EscBaseFiles {

    /** Serialization hooks, which are called only by the serialization machinery; they are not verified
     * until the java.io serialization classes are specified */
    public static final String serializationMethods = "readObject,writeObject,readObjectNoData,readResolve,writeReplace";

    /** The java.base sources, relative to OpenJMLTest */
    public static final String javaBase = "../OpenJMLsrc/src/java.base/share/classes";

    @Parameters
    static public Collection<String[]> datax() {
        return SpecsFolders.part(SpecsFolders.foldersWith("expected-verify"::equals, null), "expected-verify");
    }

    /** The folder for the class under test, named as the class with '.' replaced by '-' */
    /*@ non_null*/
    private String foldername;

    public SpecsVerify(String foldername) {
        super("", null);
        this.foldername = foldername;
    }

    @Override @org.junit.Before
    public void setUp() throws Exception {
        super.setUp();
        expectedExit = -1;
    }

    /** Skips the test of this class if it has a 'skip-verify' file */
    void skipIfMarked() throws java.io.IOException {
        Path skip = Path.of(outDir(), "skip-verify");
        if (Files.exists(skip)) Assume.assumeTrue(Files.readString(skip).trim(), false);
    }

    String outDir() {
        return SpecsFolders.path(foldername);
    }

    String className() {
        return foldername.replace('-', '.');
    }

    /** The class's java.base source file */
    String sourceFile() {
        String file = javaBase + "/" + className().replace('.', '/') + ".java";
        assertTrue("No java.base source for " + className() + ": " + file, new File(file).isFile());
        return file;
    }

    /** The option that makes the source file part of java.base */
    String patchOption() {
        return "--patch-module=java.base=" + new File(sourceFile()).getParent();
    }

    /** ESC of the implementation against its specs */
    @Test
    public void testVerify() throws Exception {
        skipIfMarked();
        var args = new ArrayList<String>(java.util.List.of(patchOption(), "--check-feasibility=return",
                "--exclude=" + serializationMethods));
        Path options = Path.of(outDir(), "options-verify");
        if (Files.exists(options)) {
            for (String line: Files.readAllLines(options)) if (!line.isBlank() && !line.strip().startsWith("#")) args.add(line.trim());
        }
        escOnFilesWithSuffix("-verify", sourceFile(), outDir(), args.toArray(new String[0]));
    }
}
