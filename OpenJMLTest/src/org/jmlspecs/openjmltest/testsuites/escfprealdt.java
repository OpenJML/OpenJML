package org.jmlspecs.openjmltest.testsuites;

import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** The escfpreal tests with the datatype encoding of the --fpreal sort (--fpreal-encoding=datatype) */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfprealdt extends escfpreal {

    @Override
    public void setUp() throws Exception {
        super.setUp();
        addOptions("--fpreal-encoding=datatype");
    }

    // z3 times out in method math with the default seed, given the (now fixed) axiom order of #1238; any nonzero
    // seed tried proves it in seconds (#1240). cvc5 gives up on math for any seed.
    @Override
    @org.junit.Test
    public void testVacuityFails() {
        addOptions("--solver-seed=42");
        super.testVacuityFails();
    }
}
