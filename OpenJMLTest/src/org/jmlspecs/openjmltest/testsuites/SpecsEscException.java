package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.SpecsEscBase;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** SpecsEscBase's tests for the class folders in testspecs/exception */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class SpecsEscException extends SpecsEscBase {

    static final String group = "exception";

    @Parameters
    static public Collection<String[]> datax() {
        return SpecsFolders.part(SpecsFolders.testFolders(group), "expected");
    }

    public SpecsEscException(String foldername) {
        super(group, foldername);
    }
}
