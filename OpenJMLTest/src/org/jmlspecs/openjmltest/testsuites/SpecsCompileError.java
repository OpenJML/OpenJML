package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;
import java.util.List;

import org.junit.runner.RunWith;
import org.junit.runners.Parameterized.Parameters;

import org.openjml.runners.ParameterizedWithNames;

/** Runs SpecsBase's check on a class whose test program does not compile (a non-public class), whose
 * expected output is the compile error: the check must report the diagnostics, not crash (#1142).
 * Side effect: the inherited SpecsBase.clean() also runs here, so when runpar runs this suite alongside
 * SpecsBase it can delete the 'declared-actual' and 'actual-check' files that a failing SpecsBase run just wrote. */
@RunWith(ParameterizedWithNames.class)
public class SpecsCompileError extends SpecsBase {

    public SpecsCompileError(String classname) {
        super(classname);
    }

    @Parameters
    static public Collection<String[]> data() {
        return List.<String[]>of(new String[]{"java.lang.StringCoding"});
    }
}
