package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.SFBugsBase;
import org.jmlspecs.openjml.Main;

import java.util.*;

import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** Part 3 of the escsf tests (formerly SFBugs) (split in three so that no one suite dominates a parallel run); the
 * shared setup and helper methods are in SFBugsBase. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escsf3 extends SFBugsBase {

    @Test
    public void gitbug643() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test
    public void gitbug644() {
        expectedExit = 6;
        helpEscSimple();
    }
        
    @Test
    public void gitbug647() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug648() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug648a() {
        expectedExit = 6;
        helpEscSimple("-cp","test/gitbug648");
    }
    
    @Test
    public void gitbug650() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug650a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug650b() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug650c() {
        helpEscSimple();
    }

    @Test
    public void gitbug651() {
        helpEscSimple();
    }

    @Test
    public void gitbug651a() {
        expectedExit = 1;
        helpEscSimple(); 
    }   
        
    @Test
    public void gitbug651b() {
        helpEscSimple();
    }

    // #651: the default invariant set does not include fields of parameters (failures by design;
    // the 'invariants' clause is the remedy, see escinvariants)
    @Test
    public void gitbug651c() {
        helpEscSimple();
    }

    @Test
    public void gitbug653() {
        helpEscSimple("--specs-path=test/gitbug653");
    }

    @Test
    public void specsAttrOnce() {
        // A binary class's method specs are type-checked once, not again when ESC uses them
        helpEscSimple("--specs-path=test/specsAttrOnce");
    }

    @Test
    public void noStateClassSpecs() {
        // A binary class's invariant, attributed while attributing a no_state method, is not held to no_state rules
        helpEscSimple("--specs-path=test/noStateClassSpecs");
    }
    
    @Test
    public void gitbug1108() {
        // A pure constructor leaves pure-method values of pre-existing objects unchanged
        helpEscSimple("--method=Test.receiver,Test.argument,Test.notPure");
    }

    @Test
    public void gitbug1108a() {
        // Facts about another class's final static field survive a pure constructor call
        helpEscSimple("--method=Test.staticOfOtherClass");
    }

    @Test
    public void gitbug654() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug659() {
        helpEscSimple();
    }
    
    
    @Test
    public void gitbug667() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug669() {
    }
    
    @Test
    public void gitbug666() {
    }
    
    @Test
    public void gitbug670() {
        helpEscSimple();
    }
    
    // The crash in speculative attribution reported here (#671) is fixed; escfiles5.gitbug671a is its
    // minimal reproduction. This test, ESC of commons-collections' ListOrderedSet, is ignored: it now
    // fails only on specification problems of that unannotated library (purity conflicts with the
    // java.util specs, and type errors involving those specs), which are not the subject of #671.
    @Test @Ignore
    public void gitbug671() {
        helpEscFile("test/gitbug672/commons-collections4-4.3-sources/org/apache/commons/collections4/set/ListOrderedSet.java","test/gitbug671","--timeout=1800","-cp","test/gitbug672/commons-collections4-4.3-sources","--esc-max-warnings=1");
    }
    
    @Test @Ignore // FIXME -- nullpointer exception, time out //  // Complained of infinite run time
    public void gitbug672() {
        helpEscFile("test/gitbug672/commons-collections4-4.3-sources/org/apache/commons/collections4/bidimap/TreeBidiMap.java","test/gitbug672","--timeout=1800","-cp","test/gitbug672/commons-collections4-4.3-sources","--esc-max-warnings=1");
    }
    
    @Test
    public void gitbug676() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug677() {
        helpEscSimple("--code-math=safe");//,"-show","-method=calculateArea","-subexpressions","-ce"); // The problem manifests with safe math
    }
    
    @Test
    public void gitbug678() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug681() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug682() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug683() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug684() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug685() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug686() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug687() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug688() {
        helpEscSimple("--subexpressions");
    }
    
    @Test
    public void gitbug688err() {
        expectedExit = 1;
        helpEscSimple("--subexpressions");
    }
    
    @Test
    public void gitbug695() {
        // With the Strings theory arr2str's feasibility checks time out (#1049)
        helpEscSimple("--check-feasibility=precondition,reachable,exit,spec,assume,assert", "--no-smt-strings");
    }
    
    @Test
    public void gitbug696() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug698() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug698A() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug705() {
        helpEscSimple();
    }

    @Test
    public void gitbug711() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug712() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug716() {
        helpEscSimple();
    }
    
    @Test @Ignore // FIXME: EXAMPLE SPECS NOT YET COMPLETE
    public void gitbug717() {
        helpEscSimple();
    }
    
    @Test @Ignore // FIXME: Specs not yet finished
    public void gitbug718() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug718a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug718x1() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug718x2() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug718x4() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug719() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug719a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug722() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug733() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug733a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug734() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug736() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug737() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug738() {
        helpEscSimple("--warn=missing-measured-by","--check-feasibility=none");
    }
    
    @Test
    public void gitbug738a() {
        helpEscSimple("--check-feasibility=none");
    }
    
    @Test
    public void gitbug740() {
        helpEscSimple("--check-feasibility=none");
    }
    
    @Test
    public void gitbug741() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test
    public void gitbug888() {
        helpEscSimple("--check-feasibility=all");
    }
    
    @Test
    public void gitbug888a() {
        helpEscSimple("--check-feasibility=basic");
    }
    
    @Test
    public void gitbug702() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void gitbug998() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug999() {
        helpEscSimple();
    }

    @Test
    public void gitbug1093() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void gitbug1093a() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void gitbug1094() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void gitbug1392a() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void gitbug1392b() {
        expectedExit = 6;
        helpEscSimple();
    }

    /** The message of an exception class that overrides getMessage() follows the fields it is computed from (#1244) */
    @Test
    public void gitbug1244() {
        expectedExit = 6;
        helpEscSimple();
    }

    /** String + and conversions of primitive values to String satisfy a reads clause (#1244) */
    @Test
    public void gitbug1244b() {
        expectedExit = 6;
        helpEscSimple("--check-accessible");
    }

    /** getMessage() and getLocalizedMessage() may have different results (#1392) */
    @Test
    public void gitbug1392d() {
        expectedExit = 6;
        helpEscSimple();
    }
    
    /** An undefined call in a specification says when the cause is that the callee may throw */
    @Test
    public void gitbug1510() {
        expectedExit = 6;
        helpEscSimple();
    }

    @Test
    public void rise4fun() {
        helpTGNoOptions("--check-feasibility=precondition,exit");
    }

}
