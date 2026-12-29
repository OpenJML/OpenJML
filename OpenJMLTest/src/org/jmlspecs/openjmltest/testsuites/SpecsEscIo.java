package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.SpecsEscBase;
import org.jmlspecs.openjmltest.SpecsFolders;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** SpecsEscBase's tests for the class folders in testspecs/io */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class SpecsEscIo extends SpecsEscBase {

    static final String group = "io";

    @Parameters
    static public Collection<String[]> datax() {
        return SpecsFolders.part(SpecsFolders.testFolders(group), "expected");
    }

    public SpecsEscIo(String foldername) {
        super(group, foldername);
    }
}
