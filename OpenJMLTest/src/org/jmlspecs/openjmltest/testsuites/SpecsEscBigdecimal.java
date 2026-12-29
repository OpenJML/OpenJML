package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.SpecsEscBase;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** SpecsEscBase's tests for the class folders in testspecs/bigdecimal */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class SpecsEscBigdecimal extends SpecsEscBase {

    static final String group = "bigdecimal";

    @Parameters
    static public Collection<String[]> datax() {
        return SpecsFolders.part(SpecsFolders.testFolders(group), "expected");
    }

    public SpecsEscBigdecimal(String foldername) {
        super(group, foldername);
    }
}
