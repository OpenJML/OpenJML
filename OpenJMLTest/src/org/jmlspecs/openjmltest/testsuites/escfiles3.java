package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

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
public class escfiles3 extends EscBaseFiles {

    @Override
    public void setUp() throws Exception {
        super.setUp();
        ignoreNotes = true;
    }
    
    public void helpEscSimple(String... opts) {
        addOptions("--code-math=safe");
        super.helpEscSimple(opts);
    }

    @Test
    public void gitbug814() {
        helpEscSimple("--allow-pure-in-specs","--exclude=size,ks,btw,depthOfNull");
    }

    @Test
    public void gitbug814a() {
        helpEscSimple("--allow-pure-in-specs","--method=BinaryTree.Node.size");
    }

    @Test
    public void gitbug814b() {
        helpEscSimple("--allow-pure-in-specs","--method=ks","--esc-max-warnings=1");
    }

    @Test
    public void gitbug814c() {
        helpEscSimple("--allow-pure-in-specs","--method=BinaryTree.Interval.size");
    }

    @Test
    public void gitbug814d() {
        helpEscSimple("--allow-pure-in-specs","--method=btw","--esc-max-warnings=1");
    }

    @Test
    public void gitbug814e() {
        helpEscSimple("--allow-pure-in-specs","--method=depthOfNull");
    }

    // This actually does not appear to be related to the other gitbug814 tests
    @Test
    public void gitbug814z() {
        helpEscSimple();
    }
    
    @Test @Ignore // non-linear integer arithmetic times out
    public void gitbug943() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug943a() {
        helpEscName("gitbug943", "--check-feasibility=none", "--method=myGCD");
    }
    
    @Test
    public void gitbug950() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug955() {
        helpEscSimple("--allow-pure-in-specs");
    }
    
    @Test
    public void gitbug955a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug671a() {
        // A conditional with a generic method call as a branch, as a method argument (#671)
        helpEscSimple();
    }

    @Test
    public void gitbug963() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug963a() {
        helpEscSimple();
    }

    @Test
    public void gitbug963b() {
        // A conditional with a \seq concatenation as a branch (part of #963)
        helpEscSimple();
    }
    
    @Test
    public void gitissue62() {
        helpEscSimple();
    }
    
    @Test
    public void gitissue62b() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug969() {
        helpEscSimple();
    }

    @Test
    public void gitbug969a() {
        helpEscSimple();
    }

    @Test
    public void gitbug969b() {
        helpEscSimple();
    }

    @Test
    public void gitbug1162() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug971() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug971a() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug971b() {
        helpEscSimple();
    }
    
    @Test
    public void gitbug971c() {
        helpEscSimple();
    }

    @Test
    public void gitbug979() {
        helpEscSimple();
    }

    @Test
    public void gitbug979a() {
        helpEscSimple();
    }

    @Test
    public void gitbug979b() {
        helpEscSimple();
    }

    @Test
    public void gitbug980b() {
        helpEscSimple();
    }

    @Test
    public void gitbug980c() {
        helpEscSimple();
    }

    /** gitbug980c with requires n != 0: no reports (#896) */
    @Test
    public void gitbug980f() {
        helpEscSimple();
    }

    @Test
    public void gitbug980() {
        helpEscSimple();
    }

    @Test
    public void gitbug980a() {
        helpEscSimple();
    }

    @Test
    public void gitbug980d() {
        helpEscSimple();
    }

    @Test
    public void gitbug980e() {
        helpEscSimple();
    }

    @Test
    public void gitbug996() {
        helpEscSimple();
    }

    @Test
    public void gitbug997() {
        // Only the proofs are of interest here: the feasibility checks of methods whose specifications use
        // Math.gcd cannot be settled (a model of gcd's quantified specification) and run to the timeout.
        // The seed avoids z3's seed-0 timeout on BigGcd.mygcd (#271)
        helpEscSimple("--check-feasibility=none", "--solver-seed=1");
    }

    @Test
    public void gitbug1018() {
        // Casts between Java integral types narrow as Java does; char is unsigned; Safe math warns about an
        // out-of-range argument, Java math does not (#1018). Casts of \\bigint values: primesc1.jmlbigintCasts
        helpEscSimple("--check-feasibility=none","--exclude=main");
    }

    @Test
    public void specsStringContains() {
        // String.contains is pure and specified (Specs PR #26)
        helpEscSimple();
    }

    @Test
    public void gitbug1018modes() {
        // A failed range check of a cast is hard, soft or quiet according to --arithmetic-failure, as for
        // arithmetic operations (#1018)
        helpEscSimple("--check-feasibility=none");
    }

    @Test
    public void gitbug1018bv() {
        // As gitbug1018, with the bit-vector encoding, in which a char is widened with zeros (#1018) and compared
        // as an int (#1020)
        helpEscSimple("--check-feasibility=none","--exclude=main","--esc-bv=true");
    }

    @Test
    public void gitbug1020() {
        // With the bit-vector encoding, char operands of a comparison are compared as unsigned values (#1020)
        helpEscSimple("--check-feasibility=none","--esc-bv=true");
    }

    @Test
    public void gitbug1024() {
        // The axioms for a method inherited from Object include that the receiver is not null (#1024)
        helpEscSimple("--check-feasibility=none");
    }

    @Test
    public void gitbug1012a() {
        // An item of --method that matches no method gets a command-line warning (#1012)
        helpEscSimple("--check-feasibility=none","--method=inc,inx");
    }

    @Test
    public void gitbug997a() {
        // User-written gcd specifications with % and / by a quantified variable: refuted promptly, not
        // a matching loop; quantified % and / are still instantiated from % and / outside the quantifier
        helpEscSimple("--check-feasibility=none");
    }

    @Test
    public void gitbug1000() {
        helpEscSimple();
    }

    @Test
    public void gitbug1001() {
        // \sum, \product and \num_of, translated into recursive SMT functions (a port of PR #773)
        helpEscSimple();
    }

    @Test
    public void gitbug1006() {
        // NullField for a field declared only in the .jml file is reported in the .jml file
        helpEscSimple();
    }

    
    @Test
    public void byteQuant() {
        helpEscSimple();
    }
    
    // The following are split into multiple tests to minimize the combinatorial non-determinism in the output
    @Test
    public void sfbug420() {
        helpEscSimple("--exclude=count;itemAt;main;isEmpty;push;top");
    }
    
    @Test
    public void sfbug420a() {
        helpEscSimple("--method=count");
    }
    
    @Test
    public void sfbug420b() {
        helpEscSimple("--method=itemAt");
    }
    
    @Test
    public void sfbug420c() {
        helpEscSimple("--method=main");
    }
    
    @Test
    public void sfbug420d() {
        helpEscSimple("--method=isEmpty");
    }
    
    @Test
    public void sfbug420e() {
        helpEscSimple("--method=push");
    }
    
    @Test
    public void sfbug420eOK() {
        helpEscSimple("--method=push"); // FIXME - not sure wheterh or not all methods should be checked here
    }
    
    @Test
    public void sfbug420f() {
        helpEscSimple("--method=top");
    }
    
    @Test
    public void sfbug420X() {
        helpEscSimple();
    }
    
    @Test  // TODO - could use some additional investigation as to what this submitted file set is supposed to do
    public void escrmloop() {
        helpEscSimple("--check-feasibility=none","--timeout=60");
    }
    
    @Test
    public void escrmloop2() {
        expectedExit = 1;
        helpEscSimple();
    }
    
    @Test @Ignore // lambda specs not yet implemented
    public void escFPcompose() {
        helpEscSimple();
    }
    
    @Test
    public void escLemma() {
        helpEscSimple("--check-feasibility=none");
    }
    
    @Test
    public void escOld() {
        helpEscSimple();
    }
    
    @Test
    public void escOldState() {
        helpEscSimple();
    }
    
    @Test
    public void exceptionCancel() {
        helpEscSimple();
    }
    
    @Test
    public void buggyCalculator() {
        helpEscSimple();
    }

    @Test
    public void buggyCalculatorBV() {
        helpEscSimple("--esc-max-warnings=1","--timeout=600");
    }

    @Test
    public void buggyCalculatorBV2() {
        helpEscSimple("--esc-max-warnings=1","--timeout=600");
    }

    @Test
    public void buggyRandomNumbers() {
        helpEscSimple();
    }

    @Test @Ignore // times out -- see testPrime for fixed version
    public void buggyPrimeNumbers() {
        helpEscSimple();
    }

    @Test @Ignore // FIXME - unclear why fails
    public void buggyPalindrome() {
        helpEscSimple();
    }

    @Test
    public void escException() {
        helpEscSimple();
    }

    @Test
    public void preold() {
        helpEscSimple();
    }
    

    @Test
    public void preold2() {
        expectedExit = 1;
        helpEscSimple();
    }

    @Test
    public void nullableOld() {
        helpEscSimple();
    }

    @Test
    public void staticOld() {
        expectedExit = 1;
        helpEscSimple();
    }

    @Test
    public void gitbug942() {
        helpEscSimple();
    }

    // A model method that calls methods whose specs allow a RuntimeException is reported (#1390)
    @Test
    public void gitbug942_throws() {
        helpEscSimple();
    }

    @Test
    public void prelabel() {
        helpEscSimple();
    }

    @Test
    public void helper() {
        helpEscSimple("--warn=implicit-helper");
    }

    @Test
    public void argnullity() {
        helpEscSimple();
    }

    @Test
    public void nonnullFormalPosition() {
        helpEscFile("test/nonnullFormalPosition/TestJava.java", "test/nonnullFormalPosition", "-sourcepath", "test/nonnullFormalPosition", "--method=m");
    }
    
    @Test
    public void returnNullity() {
        helpEscSimple();
    }

    // .jml field initializers (#774): the value after initialization, pure, checked like JML expressions
    @Test
    public void gitbug774() {
        helpEscSimple();
    }

    @Test
    public void gitbug774a() {
        helpEscSimple();
    }

    @Test
    public void gitbug774b() {
        helpEscSimple();
    }

    @Test
    public void gitbug774c() {
        helpEscSimple();
    }

    // The .jml initializer of a static field, checked at the end of <clinit> (#774, #1152)
    @Test
    public void gitbug774d() {
        helpEscSimple();
    }

    @Test
    public void gitbug774e() {
        helpEscSimple();
    }

    @Test
    public void gitbug774f() {
        helpEscSimple("--spec-math=safe");
    }

    // The current z3 proves this nonlinear goal, on which z3-4.10.2 answered 'unknown' with an internal error and a
    // model that is no counterexample (#870, smtlib/jSMTLIB#253, not to be fixed)
    @Test
    public void gitbug870() {
        helpEscSimple();
    }

    // A conditional or short-circuit expression inside \old in a postcondition (#1095)
    @Test
    public void gitbug1095() {
        helpEscSimple("--check-feasibility=none");
    }

    // <clinit> diagnostics name the .java when the static_initializer clause is in a .jml (#1192)
    @Test
    public void gitbug1192() {
        helpEscSimple();
    }

    // With --check-feasibility=all, the implicit return and program exit of an infeasible method are at its closing brace (#1194)
    @Test
    public void gitbug1194() {
        helpEscSimple("--check-feasibility=all");
    }

    // \real 0.0 and -0.0 are equal (#1189)
    @Test
    public void gitbug1189() {
        helpEscSimple();
    }

    // A non-public library class with a .jml: the access error is reported, nothing crashes (#1142)
    @Test
    public void gitbug1142() {
        helpEscSimple();
    }

    // Shifts mask the distance and wrap, as Java does; safe math reports an out-of-range distance (#1139)
    @Test
    public void gitbug1139() {
        helpEscSimple();
    }

    // Keywords from extension classes once missing from the fallback list: recommends, <==>, ==> (#1176)
    @Test
    public void gitbug1176() {
        helpEscSimple();
    }

    // An escaping Error is not constrained by JML: no signals_only or exit-invariant failures (#1191)
    @Test
    public void gitbug1191() {
        helpEscSimple();
    }

    // Generic method call as a statement, T fixed by a Class<T> argument, lambda argument (#1169)
    @Test
    public void gitbug1169() {
        helpEscSimple();
    }

    // .jml result types that use the method's own type parameters match the source class (#1136)
    @Test
    public void gitbug1136() {
        helpEscSimple();
    }

    // .jml result types that use the method's own type parameters match a binary class (#1136)
    @Test
    public void gitbug1136_binary() {
        helpEscSimple("--specs-path", "test/gitbug1136_binary/specs");
    }

    // A .jml method type parameter named differently from the binary class's is an error (#1136)
    @Test
    public void gitbug1136_binaryName() {
        helpEscSimple("--specs-path", "test/gitbug1136_binaryName/specs");
    }
    // Enum axioms for an enum known only from its class file (#1126)
    @Test
    public void gitbug1126_binaryEnum() {
        helpEscSimple();
    }

    // Enum ordinals follow the .java even when the .jml declares only some constants (#1126)
    @Test
    public void gitbug1126_partialJml() {
        helpEscSimple();
    }

    // values() returns a new array on each call (#1126)
    @Test
    public void gitbug1126_values() {
        helpEscSimple();
    }

    // Enum axioms use java.lang.Enum's name and ordinal, not fields the enum declares (#1127)
    @Test
    public void gitbug1127_enumFields() {
        helpEscSimple();
    }

    // No warnings about an omitted private field 'name' of a binary enum's .jml (#1127)
    @Test
    public void gitbug1127_binaryEnumJml() {
        helpEscSimple("--specs-path", "test/gitbug1127_binaryEnumJml/specs");
    }

    // A spec_pure method keeps its value across heap updates disjoint from its reads clause (#1221)
    @Test
    public void gitbug1221_readsFrame() {
        helpEscSimple();
    }

    // A spec_pure method keeps its value across a one-sided 'if' and across pure-constructor allocations (#1158)
    @Test
    public void gitbug1158_ifFrame() {
        helpEscSimple();
    }

    // System.setProperty: NullPointerException for a null key or value, IllegalArgumentException for an empty key (#1206)
    @Test
    public void gitbug1206() {
        helpEscSimple();
    }

    // A failed precondition of a call in an inlined model program is reported in the model program's file (#1206)
    @Test
    public void gitbug1206pos() {
        helpEscSimple("--specs-path", "test/gitbug1206pos/specs");
    }

    // \invariant_for of a class whose invariant mentions \invariant_for of the same class is an opaque predicate (#1212)
    @Test
    public void gitbug1212() {
        helpEscSimple();
    }

    // A field in one active spec case's frame but not another's is not written by the callee (#1237)
    @Test
    public void gitbug1237() {
        helpEscSimple();
    }

    // Object.equals is not pure: an override may assign privateState; specs use the model method isEqualTo (#8)
    @Test
    public void gitbug8() {
        helpEscSimple();
    }

    // returns, throws, breaks and continues clauses of refining statements are checked (#867)
    @Test
    public void gitbug867() {
        helpEscSimple();
    }

    // A frame location with a null receiver denotes no locations (#1257)
    @Test
    public void gitbug1257() {
        helpEscSimple();
    }

    // A bad option value is warned about once per run, not once per method (#1249)
    @Test
    public void gitbug1249() {
        helpEscSimple("--solver-seed=-2", "--timeout=abc", "--timeout-method=xyz");
    }

    // Negative timeouts are rejected on the command line (#1249)
    @Test
    public void gitbug1249neg() {
        helpEscSimple("--timeout=-5", "--timeout-method=-1");
    }

    // A caller may use a code spec case only when the receiver's dynamic type is exactly the declaring class (#1256)
    @Test
    public void gitbug1256() {
        helpEscSimple();
    }

    // Model methods never throw, whatever kind of spec case they have (#1390)
    @Test
    public void gitbug1390() {
        helpEscSimple();
    }

    // A code case is not used for a call that might run an override (#1243)
    @Test
    public void gitbug1243() {
        helpEscSimple();
    }

    // Default frame clauses of an inline method are used to verify it, but not at calls (#1404)
    @Test
    public void gitbug1404() {
        helpEscSimple();
    }

    // --defaults=constructor:pure applies only to constructors, not to ordinary methods (#1404)
    @Test
    public void gitbug1404defaults() {
        helpEscSimple("--defaults=constructor:pure");
    }

    // Code cases at super calls, final methods and classes, calls on this, frames, and as the only spec case (#1256, #1243)
    @Test
    public void gitbug1256_calls() {
        helpEscSimple();
    }

    // A constructor's writes to objects other than the one it constructs are frame-checked (#1236)
    @Test
    public void gitbug1236() {
        helpEscSimple("--check-feasibility=none");
    }

    // In a constructor, callee frames and reads of bare field names are frame-checked (#1262)
    @Test
    public void gitbug1262() {
        helpEscSimple("--check-feasibility=none");
    }

    // A null argument to a model method's String parameter, in a spec translated twice (#1242)
    @Test
    public void gitbug1242() {
        helpEscSimple();
    }

    // Specs of pure, not spec_pure, methods that call each other: ESC ends, and well-defined ones verify (#1281)
    @Test
    public void gitbug1281() {
        helpEscSimple();
    }

    // A \seq's length is non-negative (#1281)
    @Test
    public void gitbug1281_seqlength() {
        helpEscSimple();
    }

    // Method frames with 2-D array ranges: havoc at calls, frame containment by row and column ranges (#1329)
    @Test
    public void gitbug1329() {
        helpEscSimple();
    }

    // 2-D array ranges in frames with non-literal bounds translate to SMT (#1275)
    @Test
    public void gitbug1275() {
        helpEscSimple();
    }

    // Method axioms bind 'old' variables: String '+' in specs (#1276)
    @Test
    public void gitbug1276() {
        helpEscSimple("--method=m9,m10,m11");
    }

    // A String literal's length and characters are known in quantifier bodies and method axioms (#1290)
    @Test
    public void gitbug1290() {
        helpEscSimple();
    }

    // An assumed quantified fact about a pure method call is usable where only its spec's result term occurs (#1294)
    @Test
    public void gitbug1294() {
        helpEscSimple();
    }

    // Code after a join that jumps reach (method exit, catch, finally, labeled block) gets the method axioms of a
    // heap on every incoming path (#1341)
    @Test
    public void gitbug1341() {
        helpEscSimple();
    }

    // After a switch, a pure method keeps its earlier value only on the paths through cases that leave its reads
    // set alone; arrow cases do not fall through (#1384)
    @Test
    public void gitbug1384() {
        helpEscSimple();
    }

    // An invariant guarding a pure method's axioms leaves no well-definedness checks in them (#1154)
    @Test
    public void gitbug1154() {
        helpEscSimple("--method=use");
    }

    // In <clinit> and constructors finals are heap: writing one ends reads frames and no_state values (#1300)
    @Test
    public void gitbug1300() {
        helpEscSimple();
    }

    // An enum made implicitly abstract by its constant bodies matches its specification (#1266)
    @Test
    public void gitbug1266() {
        helpEscSimple();
    }

    // Same, with a separate .jml (#1266)
    @Test
    public void gitbug1266_jml() {
        helpEscSimple("--specs-path", "test/gitbug1266_jml/specs");
    }

    // Same, for an enum known only from its class file (#1266)
    @Test
    public void gitbug1266_binary() {
        helpEscSimple("--specs-path", "test/gitbug1266_binary/specs");
    }

    // 'abstract' on an enum declaration in a .jml is an error (#1266)
    @Test
    public void gitbug1266_abstractSpec() {
        helpEscSimple("--specs-path", "test/gitbug1266_abstractSpec/specs");
    }

    // The well-definedness check of an invariant assumed on entry is reported at the invariant (#1154)
    @Test
    public void gitbug1154_location() {
        helpEscSimple("--method=C.client,C.client2");
    }

    // A pure method with several spec cases, under an invariant that calls a method: its axioms leave no checks (#1107)
    @Test
    public void gitbug1107() {
        helpEscSimple("--method=test,test2");
    }

    // Only java.math.BigInteger converts implicitly to \bigint and \real (#1115)
    @Test
    public void gitbug1115() {
        helpEscSimple();
    }

    // A spec case's reads clause covers its requires and ensures; frames are per spec case (#896)
    @Test
    public void gitbug896() {
        helpEscSimple();
    }

    // A null argument for a formal nullable in an overridden method is allowed; otherwise the formal is named (#1066)
    @Test
    public void gitbug1066() {
        helpEscSimple();
    }

    // Qualified this and super: X.super.m() is not dynamically dispatched (#1129)
    @Test
    public void gitbug1129() {
        helpEscSimple();
    }

    // Qualified this and super with X more than one level out (#1129)
    @Test
    public void gitbug1129b() {
        helpEscSimple();
    }

    // Invariants of a parameter for a type established by a cast or pattern match (#1198)
    @Test
    public void gitbug1198() {
        helpEscSimple();
    }

    // \lockset is a \set<Object> extended by synchronized blocks and methods; \max and <# (#117)
    @Test
    public void gitbug117() {
        helpEscSimple();
    }

    // \lockset outside method specifications and method-body statements is not implemented (#117, #1308)
    @Test
    public void gitbug117_contexts() {
        helpEscSimple();
    }

    // A call that assigns a member of a model field's group havocs the model field (#1303)
    @Test
    public void gitbug1303() {
        helpEscSimple();
    }

    // TreeSet's mutators are not pure (#1317)
    @Test
    public void gitbug1317() {
        helpEscSimple();
    }

    // A library method with no specification or .jml declaration may change pure-method values (#1318)
    @Test
    public void gitbug1318() {
        helpEscSimple();
    }

    // A multi-dimensional range in a frame condition may change pure-method values (#1320)
    @Test
    public void gitbug1320() {
        helpEscSimple();
    }

    // callable clauses: constructors, bare and qualified names, library defaults, inaccessible items (#1277)
    @Test
    public void gitbug1277() {
        helpEscSimple();
    }

    // A compound assignment to an outer field from an inner class does not null-check the enclosing instance (#1260)
    @Test
    public void gitbug1260() {
        helpEscSimple();
    }

    // Fields with type arguments in anonymous and local classes declared in a method (#1268)
    @Test
    public void gitbug1268() {
        helpEscSimple();
    }

    // nullable_by_default inherited by local and anonymous classes (#1326)
    @Test
    public void gitbug1326() {
        helpEscSimple();
    }

    // non_null_by_default inherited by local and anonymous classes under --nullable-by-default (#1326)
    @Test
    public void gitbug1326_nonnull() {
        helpEscSimple("--nullable-by-default");
    }

    // X.this in an old state: frame clauses and \old (#1315)
    @Test
    public void gitbug1315() {
        helpEscSimple();
    }

    // In an inner class, a frame clause naming an outer field by its simple name denotes the enclosing instance's field (#1314)
    @Test
    public void gitbug1314() {
        helpEscSimple();
    }

    // An untranslatable assigns or reads clause of a callee is treated as \everything at calls (#1228)
    @Test
    public void gitbug1228() {
        helpEscSimple();
    }

    // An untranslatable assigns or reads clause of the method being checked is treated as \everything (#1316)
    @Test
    public void gitbug1316() {
        helpEscSimple();
    }

    // A pure method's value survives a chain of calls when an intermediate state uses it at another argument (#1323)
    @Test
    public void gitbug1323() {
        helpEscSimple();
    }

    // A container's equality follows its elements' state; theHashCode agrees with isEqualTo (#1255)
    @Test
    public void gitbug1255() {
        helpEscSimple();
    }

    // Trace readability: callee clauses cited in their own file, call preconditions named by the call,
    // no 'requires true' or library-spec lines, spec-case header wording, associated-location line (#505)
    @Test
    public void gitbug505() {
        helpEscSimple("--trace");
    }

    @Test
    public void gitbug1340() {
        helpEscSimple();
    }

    @Test
    public void gitbug1293() {
        helpEscSimple();
    }

    @Test
    public void gitbug1347() {
        helpEscSimple();
    }

    @Test
    public void gitbug1293_everything() {
        helpEscSimple("--warn=implicit-everything");
    }

    // Calendar.set(y,m,d...), Collections.sort and Matcher.replaceAll/replaceFirst are not pure (#1330)
    @Test
    public void gitbug1330() {
        helpEscSimple();
    }

    // One Assignable violation at a call to a multi-case callee is reported once (#1365)
    @Test
    public void gitbug1365() {
        helpEscSimple();
    }

    // A reads frame includes the locations that maps clauses put into its data groups; maps clauses are expanded
    // with the frame's receiver (#1254)
    @Test
    public void gitbug1254() {
        helpEscSimple();
    }

    // The data groups of the elements of an array (a[*].g) or \seq (s.g) in maps clauses, frames and havocs (#1254)
    @Test
    public void gitbug1254_elems() {
        helpEscSimple();
    }

    // An inherited spec case whose reads names obj.equalityState with obj: Object does not see a subclass's maps
    // clauses (#1254, #1302)
    @Test
    public void gitbug1254_inherited() {
        helpEscSimple();
    }

    // A call havocs p.f for a formal p whose type is unrelated to the callee's class (#1373)
    @Test
    public void gitbug1373() {
        helpEscSimple();
    }

    // A .jml may specify the source class's implicit default constructor (#1375)
    @Test
    public void gitbug1375() {
        helpEscSimple();
    }

    // A Java method declared in a .jml that the source class only inherits is an error, not a crash (#1375)
    @Test
    public void gitbug1375_inherited() {
        helpEscSimple();
    }

    // A pure method keeps its value along every path back to an earlier heap, not only the first one found (#1381)
    @Test
    public void gitbug1381() {
        helpEscSimple();
    }

    // An inherited postcondition calling a model method the receiver's class overrides binds the override's
    // formals (#1245)
    @Test
    public void gitbug1245() {
        helpEscSimple();
    }

    // Object.hashCode's identityHashCode case applies only to an exact Object (#1263)
    @Test
    public void gitbug1263() {
        helpEscSimple();
    }

    // The result of a spec_pure method, assigned in a loop, needs an invariant relating it to existing objects (#1408)
    @Test
    public void gitbug1408() {
        helpEscSimple();
    }

    // A reference read from an array element is null or already allocated (#1409)
    @Test
    public void gitbug1409() {
        helpEscSimple();
    }

    // Several frame clauses in a specification case or on a loop mean the intersection of their frames
    @Test
    public void gitbug1414() {
        helpEscSimple();
    }

    // A local variable written in a loop must be in each of the loop frame clauses
    @Test
    public void gitbug1414_local() {
        helpEscSimple();
    }

    // Loops, havoc statements and block specifications havoc the contents of data groups, as calls do
    @Test
    public void gitbug1444() {
        helpEscSimple();
    }

    // The frame of a block specification: checked, and inferred if there is no assignable clause
    @Test
    public void gitbug1444_block() {
        helpEscSimple();
    }

    // Final fields in the frames of loops, havoc statements and blocks in constructors
    @Test
    public void gitbug1444_ctor() {
        helpEscSimple();
    }

    // Containment of o.* in a frame, for calls, loops and havoc statements
    @Test
    public void gitbug1444_wild() {
        helpEscSimple();
    }

    // A group of another object that is mapped into a group stands for the fields in it, in havocs, frames and reads clauses
    @Test
    public void gitbug1441() {
        helpEscSimple();
    }

    // The same for groups that contain themselves by way of maps clauses
    @Test
    public void gitbug1441_cycles() {
        helpEscSimple();
    }

    // The invariants, after a call, of the objects in a group that the call may change
    @Test
    public void gitbug1441_invariants() {
        helpEscSimple();
    }

    // Partially overlapping frames of a callee: a known failure until #1416 is fixed
    @Test
    public void gitbug1416() {
        helpEscSimple();
    }

    // Bitwise operations with a constant operand have exact Int forms and need no bit-vectors (#1391)
    @Test
    public void gitbug1391() {
        helpEscSimple();
    }

    // --esc-bv=mixed: only values joined to a bitwise operation with no exact Int form are bit-vectors (#1391)
    @Test
    public void gitbug1391mixed() {
        helpEscSimple("--esc-bv=mixed");
    }

    // A bit operation reached only through a callee's spec, with String literals (#1388, #1391)
    @Test
    public void gitbug1391late() {
        helpEscSimple();
    }

    // A switch expression as an operand of && or || (#1398)
    @Test
    public void gitbug1398() {
        helpEscSimple();
    }

    // A switch expression in a quantified expression is not implemented (#1398)
    @Test
    public void gitbug1398quant() {
        helpEscSimple();
    }

    // java.io specs that left no normal return, or gave a wrong value (#1349)
    @Test
    public void gitbug1349() {
        helpEscSimple();
    }

    // Output to a closed PrintStream returns normally and sets the error state (#1349)
    @Test
    public void gitbug1349closed() {
        helpEscSimple();
    }

    // What each java.io stream class does after close() (#1349)
    @Test
    public void gitbug1349afterclose() {
        helpEscSimple();
    }

    // printf and String.format throw unless String.validFormat(format) (#1349)
    @Test
    public void gitbug1349format() {
        helpEscSimple();
    }

    // Library specs for converting strings to numbers (#1353)
    @Test
    public void gitbug1353() {
        helpEscSimple();
    }

    // A callee with a model program case and an exceptional case (#1424)
    @Test
    public void gitbug1424() {
        helpEscSimple();
    }

    // Casts of \real and \bigint values to float and double (#1345)
    @Test
    public void gitbug1345() {
        helpEscSimple();
    }

    // Queue and Deque methods of ArrayDeque and LinkedList: null results on an empty deque, offer (#1351)
    @Test
    public void gitbug1351() {
        helpEscSimple();
    }

    // Specs of Deque.addFirst, addLast and push (#1351)
    @Test
    public void gitbug1351_add() {
        helpEscSimple();
    }

    // Specs of the Queue and Deque methods that remove an end element (#1351)
    @Test
    public void gitbug1351_remove() {
        helpEscSimple();
    }

    // Removal through an iterator changes the underlying collection (#1352)
    @Test
    public void gitbug1352() {
        helpEscSimple();
    }

    // Removal through a view (subList, keySet, values, entrySet) changes the underlying collection (#1352)
    @Test
    public void gitbug1352_views() {
        helpEscSimple();
    }

    // Frames, nested views, iterators of views and unrelated collections, with library views and user classes (#1352)
    @Test
    public void gitbug1352_links() {
        helpEscSimple();
    }

    // Existing subLists, longer chains of views, Arrays.asList and its array, and a new object linked to an old array (#1352)
    @Test
    public void gitbug1352_gaps() {
        helpEscSimple();
    }

    // Library specs of Arrays.sort, binarySearch, fill and copyOfRange agree with Java (#1350)
    @Test
    public void gitbug1350() {
        helpEscSimple();
    }

    // Library specs' preconditions allow calls that are legal in Java (#1360)
    @Test
    public void gitbug1360() {
        helpEscSimple();
    }

    // The spec of Math.cbrt covers all values (#1360). z3 takes minutes.
    @Test
    public void gitbug1360_cbrt() {
        helpEscSimple("--prover=cvc5-1.3.2");
    }

    // The sign of Math.copySign's result for a NaN sign argument is unspecified (#1360)
    @Test
    public void gitbug1360_copySign() {
        helpEscSimple();
    }

    // The same, in the --fpreal model (#1360)
    @Test
    public void gitbug1360_copySignReal() {
        helpEscFile("test/gitbug1360_copySign", "test/gitbug1360_copySignReal", "--code-math=safe", "--fpreal");
    }

    // allow, forbid, ignore on calls whose specs have no recommends clauses, and on casts (#1440)
    @Test
    public void gitbug1440() {
        helpEscSimple();
    }

    // Line annotations in interfaces, enums, records, nested, local and anonymous classes (#1440)
    @Test
    public void gitbug1440_places() {
        helpEscSimple();
    }

    // Warnings for line annotations that can have no effect (#1440)
    @Test
    public void gitbug1440_lint() {
        helpEscSimple("--check");
    }

    // allow, forbid, ignore, catch and signals_only at calls that violate recommends clauses (#1431)
    @Test
    public void gitbug1431() {
        helpEscSimple();
    }

    // More than one of allow, forbid, ignore on a line: the most specific exception applies (#1431)
    @Test
    public void gitbug1431_lines() {
        helpEscSimple();
    }

    // Library specs with recommends clauses: calls that may violate them are reported (#1431)
    @Test
    public void gitbug1431_reports() {
        helpEscSimple();
    }

    // Library specs with recommends clauses: no warnings for ordinary calls that satisfy them (#1431)
    @Test
    public void gitbug1431_specs() {
        helpEscSimple();
    }

    // The frame of a call after an exception that a recommends clause describes
    @Test
    public void gitbug1431_frame() {
        helpEscSimple();
    }

    // Library specs of List.remove(Object) and ServerSocketChannel.bind agree with Java (#1439)
    @Test
    public void gitbug1439() {
        helpEscSimple();
    }

    // Library specs of String.concat, split, valueOf(char[],int,int) and getBytes agree with Java (#1357)
    @Test
    public void gitbug1357() {
        helpEscSimple();
    }

    // URI constructors do not have contradictory specs; null results of URI, File and Path methods (#1354)
    @Test
    public void gitbug1354() {
        helpEscSimple();
    }

    // Buffer and ByteBuffer: undefined mark, bounds, slices and shared arrays (#1355)
    @Test
    public void gitbug1355() {
        helpEscSimple();
    }

    // StringBuilder and StringBuffer specs: ranges, code points, surrogate pairs, null and self arguments, capacity (#1356)
    @Test
    public void gitbug1356() {
        helpEscSimple();
    }

    // Library specs at the limits of int and long: overflow violates a precondition, narrowing truncates (#1359)
    @Test
    public void gitbug1359() {
        helpEscSimple();
    }

    // Library methods whose specs omitted the exceptions they throw (#1358)
    @Test
    public void gitbug1358() {
        helpEscSimple();
    }

    // Library specs, mostly of security classes, that omitted exceptions or null results, or were contradictory (#1433)
    @Test
    public void gitbug1433() {
        helpEscSimple();
    }

    // A loop without a loop frame that calls a library method without specs (#1438)
    @Test
    public void gitbug1438() {
        helpEscSimple();
    }

    // Two calls of library methods with default specs (assignable \everything) each give fields new values
    @Test
    public void defaultSpecsHavoc() {
        helpEscSimple();
    }

    // Different classes, members and variables whose names could become the same SMT name (#1207)
    @Test
    public void gitbug1207() {
        helpEscSimple();
    }

    // Cipher.update may return null if there is no output (#1436)
    @Test
    public void gitbug1436() {
        helpEscSimple();
    }

    // A call of an inner-class method havocs a field of the enclosing class on the callee's enclosing instance (#1376)
    @Test
    public void gitbug1376() {
        helpEscSimple();
    }

    // The specifications a class inherits from an inner class are about the enclosing instance of the latter (#1376)
    @Test
    public void gitbug1376_subclass() {
        helpEscSimple();
    }

    // After new Sub(s), where Sub's constructor calls s.super(), s is the enclosing instance of the superclass (#1456)
    @Test
    public void gitbug1456() {
        helpEscSimple();
    }

    // An anonymous class created with a qualifier: p.new A() {...} (#1455)
    @Test
    public void gitbug1455() {
        helpEscSimple();
    }

    // Set.of throws IllegalArgumentException for duplicate elements
    @Test
    public void gitbug1460() {
        helpEscSimple();
    }

    // For-each loops check each element read into a non-null variable (#1379)
    @Test
    public void gitbug1379() {
        helpEscSimple();
    }

    // A narrowed constant is boxed as the target type, e.g. Short s = 42 (#1377)
    @Test
    public void gitbug1377() {
        helpEscSimple();
    }

    @Test
    public void gitbug1377bv() {
        // As gitbug1377, with the bit-vector encoding, in which the constant and the boxed value must have the same width
        helpEscSimple("--esc-bv=true");
    }

    // A Math or StrictMath method without parameters in a specification
    @Test
    public void gitbug1461() {
        helpEscSimple("--specs-path=test/gitbug1461/specs:../../Specs/specs");
    }

    // The result of ArrayList.clone and LinkedList.clone satisfies the invariants of its class
    @Test
    public void gitbug1462() {
        helpEscSimple();
    }

    // As gitbug1462, for Vector.clone
    @Test
    public void gitbug1462v() {
        helpEscSimple("--check-feasibility=none");
    }
}
