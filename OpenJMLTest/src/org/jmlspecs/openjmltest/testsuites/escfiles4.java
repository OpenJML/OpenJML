package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

import java.io.BufferedWriter;
import java.io.*;
import java.util.*;

import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjmltest.EscBaseFiles;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** These tests check running ESC on files in the file system, comparing the
 * output against expected files. These tests are a bit easier to create, since 
 * the file and output do not have to be converted into Strings; however, they
 * are not as easily read, since the content is tucked away in files, rather 
 * than immediately there in the test class.
 * <P>
 * To add a new test:
 * <UL>
 * <LI> create a directory containing the test files as a subdirectory of 
 * 'test'
 * <LI> add a test to this class - typically named similarly to the folder
 * containing the source data
 * </UL>
 */

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfiles4 extends EscBaseFiles {

    @Override
    public void setUp() throws Exception {
        super.setUp();
        ignoreNotes = true;
    }
    
    public void helpEscSimple(String... opts) {
        super.helpEscSimple(opts);
    }

    
    @Test
    public void gitbug362() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test
    public void gitbug450a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug450b() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test
    public void gitbug455a() {
        helpEscSimple();
    }

    @Test
    public void gitbug582() {
        expectedExit = 0;
    }


    @Test
    public void gitbug600() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug724() {
        helpEscSimple("--warn=missing-measured-by");
    }
    
    @Test
    public void gitbug725() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug726() {
        helpEscSimple("--check-feasibility=none");
    }
    
    @Test
    public void gitbug726a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug761() {
        helpEscSimple("--check");
    }
    
    @Test
    public void gitbug762() {
        helpEscSimple("--check");
    }
    
    @Test
    public void gitbug763() {
        helpEscSimple("--check-feasibility=none");
    }
    
    @Test
    public void gitbug766() {
        helpEscSimple();
    }

    @Test
    public void gitbug766a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug777() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug780a() {
        helpEscSimple("--method=marray");
    }
    
    @Test // the postcondition is false for num < 2
    public void gitbug802() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug812() {
        helpEscSimple("--code-math=safe");
    }
    
    @Test 
    public void gitbug812a() {
        helpEscSimple("--code-math=safe","--check-feasibility=none");
    }
    
    @Test
    public void gitbug816() {
        helpEscSimple();
    }
    
    // An out-of-range cast in a static constant initializer, checked in <clinit> (#861, #1152)
    @Test
    public void gitbug861() {
        helpEscSimple("--code-math=safe");
    }
    
    @Test
    public void gitbug869() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test
    public void gitbug812crash() {
        expectedExit = 1;
        helpEscSimple();
    }

    @Test
    public void gitbug872() {
        helpEscSimple();
    }

    @Test
    public void gitbug873() {
        helpEscSimple("--check");
    }
    
    @Test
    public void gitbug875() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug876() {
        helpEscSimple("--normal","--method=isNonPrime","--check-feasibility=none");
    }
    
    // gitbug877 is in escall3 as testSwitch
    
    @Test
    public void gitbug879() {
        helpEscSimple();
    }

    // The mode of a Cipher, and specs of the provider lookup (#1566)
    @Test
    public void gitbug1566() {
        helpEscSimple();
    }
}
