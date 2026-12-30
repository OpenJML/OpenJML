package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.SpecsEscBase;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** SpecsEscBase's tests for the class folders in testspecs/other */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class SpecsEscOther extends SpecsEscBase {

    static final String group = "other";

    @Parameters
    static public Collection<String[]> datax() {
        return SpecsFolders.part(SpecsFolders.testFolders(group), "expected");
    }

    public SpecsEscOther(String foldername) {
        super(group, foldername);
    }
}
