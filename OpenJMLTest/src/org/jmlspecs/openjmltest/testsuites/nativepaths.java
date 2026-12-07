package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.assertEquals;

import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjmltest.JmlTestSuite;
import org.junit.Test;

/** Tests Utils.toNativePath and Utils.toNativePathList, which let Windows users write
 *  absolute paths in URI-path, Cygwin or WSL form on the command line (Issue #1177). */
public class nativepaths extends JmlTestSuite {

    @Test
    public void gitbug1177_windowsForms() {
        assertEquals("C:/a/B.java", Utils.toNativePath("/C:/a/B.java", true));
        assertEquals("d:\\a\\B.java", Utils.toNativePath("/d:\\a\\B.java", true));
        assertEquals("C:/", Utils.toNativePath("/C:", true));
        assertEquals("C:/a/B.java", Utils.toNativePath("/cygdrive/c/a/B.java", true));
        assertEquals("D:/", Utils.toNativePath("/cygdrive/d", true));
        assertEquals("C:/a/B.java", Utils.toNativePath("/mnt/c/a/B.java", true));
        assertEquals("E:/", Utils.toNativePath("/mnt/e/", true));
    }

    @Test
    public void gitbug1177_windowsUnchanged() {
        for (String p: new String[]{ "C:\\a\\B.java", "C:/a/B.java", "a/B.java", "B.java", "\\\\host\\share\\B.java",
                "/a/B.java", "/mnt/cd/B.java", "/cygdrive/cd/B.java", "/mnt", "/CC:/B.java", "", "$SY" }) {
            assertEquals(p, Utils.toNativePath(p, true));
        }
    }

    @Test
    public void gitbug1177_otherOsUnchanged() {
        for (String p: new String[]{ "/C:/a/B.java", "/cygdrive/c/a/B.java", "/mnt/c/a/B.java", "/a/B.java" }) {
            assertEquals(p, Utils.toNativePath(p, false));
        }
    }

    @Test
    public void gitbug1177_pathLists() {
        assertEquals("C:/a;D:\\b;rel;E:/", Utils.toNativePathList("/mnt/c/a;D:\\b;rel;/cygdrive/e", true));
        assertEquals("/mnt/c/a:/b", Utils.toNativePathList("/mnt/c/a:/b", false));
    }
}
