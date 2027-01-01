package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.RacBase;

import static org.junit.Assert.fail;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Ignore;
import org.junit.Test;

/** These tests check running RAC on files in the file system, comparing the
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
public class racfiles extends RacBase {

    @Override
    @Before
    public void setUp() throws Exception {
        super.setUp();
    }
    
    @Test
    public void racchoose() {
        helpCompileRun("T");
    }
    
    @Test
    public void racJMLfunctionality() {
        helpCompileRun("racJMLfunctionality");
    }

    @Test
    public void rac1() {
        expectedRACExit = 1;
        helpCompileRun("Bug1","--rac-java-checks");
    }

    @Test
    public void rac1a() {
        helpCompileRun("Bug1");
    }

    @Test // Originally a stack overflow because of recursive invariant checks; now warned about at compile time (#1009)
    public void racbug1() {
        helpCompileOnly();
    }

    @Test // Originally a Stack overflow because of recursive check of invariant
    public void racStackTrace() {
        helpCompileRun("CantCompileRAC");
    }

    @Test // Originally crashed because of a model method in a library class
    public void racPoint() {
        helpCompileRun("Point");
    }

    @Test // Originally crashed because of a model method in a library class
    public void racPoint2() {
        helpCompileRun("Point");
    }

    @Test // Issue #1010 -- the same directory is an ESC test (escfileslist) for toString postconditions
    public void gitbug1010() {
        helpCompileRun("FirstTest","--rac-java-checks","--rac-check-assumptions");
    }

    @Test
    public void uniqueList() {
        helpCompileRun("UniqueList","--rac-java-checks","--rac-check-assumptions");
    }

    @Test 
    public void uniqueListBug1() {
        helpCompileRun("UniqueListBug1","--rac-java-checks","--rac-check-assumptions");
    }

    @Test 
    public void uniqueListBug2() {
        helpCompileRun("UniqueListBug2");
    }

    @Test
    public void testDecimal() {
        helpCompileRun("sv_rac.Decimal");
    }

    @Test
    public void testDecimal2() {
        helpCompileRun("sv_rac/Decimal");
    }
    
    @Test
    public void Dzmz() {
        expectedRACExit = 1;
        helpCompileRun("Dzmz","--rac-java-checks");
    }
    
    @Test
    public void gitbug869() {
        expectedExit = 1;
        helpCompileOnly("--specs-path=test/gitbug869");
    }
    
    @Test
    public void gitbug877() {
        helpCompileRun("ZZ");
    }
    
    @Test
    public void gitbug879() {
        expectedRACExit = 1;
        helpCompileRun("ArrayUtils","--rac-compile-to-java-assert");
    }
    
    @Test
    public void racWithMethods() {
        helpCompileRun("TestInv");
    }

    @Test
    public void racNoModel1() {
        expectedRACExit = 1;
        helpRac("test/racNoModel","test/racNoModel/test1","NoModelTest","--rac-missing-model-rep=skip");
    }

    @Test
    public void racNoModel2() {
        expectedRACExit = 1;
        helpRac("test/racNoModel","test/racNoModel/test2","NoModelTest","--rac-missing-model-rep=fail");
    }

    @Test
    public void racNoModel3() {
        helpRac("test/racNoModel","test/racNoModel/test3","NoModelTest","--rac-missing-model-rep=zero");
    }

    @Test
    public void racNoModel6() {
        expectedExit = 2;
        runrac=false;
        helpRac("test/racNoModel","test/racNoModel/test6","NoModelTest","--rac-missing-model-rep=zzz");
    }

    @Test
    public void racNoModel7() { // Same result as test1
        expectedRACExit = 1;
        helpRac("test/racNoModel","test/racNoModel/test1","NoModelTest","--rac-missing-model-rep=");
    }
    
    @Test
    public void racNoModelInh1() {
        expectedRACExit = 1;
        helpRac("test/racNoModelInh","test/racNoModelInh/test1","NoModelTest","--rac-missing-model-rep=skip");
    }

    @Test
    public void racNoModelInh2() {
        expectedRACExit = 1;
        helpRac("test/racNoModelInh","test/racNoModelInh/test2","NoModelTest","--rac-missing-model-rep=fail");
    }

    @Test
    public void racNoModelInh3() {
        helpRac("test/racNoModelInh","test/racNoModelInh/test3","NoModelTest","--rac-missing-model-rep=zero");
    }

    @Test
    public void racNoModelInh6() {
        expectedExit = 2;
        runrac=false;
        helpRac("test/racNoModelInh","test/racNoModelInh/test6","NoModelTest","--rac-missing-model-rep=zzz");
    }

    @Test
    public void racNoModelInh7() { // Same result as test1
        expectedRACExit = 1;
        expectedExit = 0;
        helpRac("test/racNoModelInh","test/racNoModelInh/test1","NoModelTest","--rac-missing-model-rep=");
    }

    @Test
    public void racMainActivity() {
        runrac = false; // FIXME: Don't try running executable until we supply some input
        //rac = new String[]{jdk, "-classpath","bin"+z+"bin-runtime"+z+"testcompiles"+z+"test/racaddng/jmlunitng.jar",null};
        helpCompileRun("MainActivity");
    }


    @Test
    public void racMainActivityMicro() {
        helpCompileRun("CharAt");
    }

    @Test // FIXME - should we allow and compensate for \result in an \old environment
    public void racold() {
        expectedExit = 1;
        runrac = false;
        helpCompileRun("ArrayExample");
    }
    
    @Test
    public void racHans2() {
        rac = new String[]{jdk, "-ea", "-classpath","../OpenJML/bin"+z+"../OpenJML/bin-runtime"+z+"testcompiles/"+getTestName()+z+"test/hans/OpenJMLTest/bin"+z+"test/hans/icecapSDK/src",null};

        runrac = true;
        helpRac("test/racHans2/account",
                "test/racHans2",
                "account.AllTests",
                "-cp","test/hans/OpenJMLTest/bin"+z+"test/hans/icecapSDK/src"+z+"test/racHans2",
                //"-rac",
                "--specs-path","test/racHans2/specs",
                "--rac-check-assumptions","--rac-java-checks","--show-not-implemented","--nullable-by-default","-Xlint:none"
                );
    }

    @Test
    public void racHansStorage() {
    	expectedRACExit = 0;
    	helpRac("test/racHansStorage/StorageParameters.java","test/racHansStorage","StorageParameters","--rac-check-assumptions","--specs-path=test/racHansStorage");
    	rac = null;
    }

    @Test
    public void racHansStorageA() {
    	expectedRACExit = 0;
    	helpRac("test/racHansStorage/StorageParameters.java","test/racHansStorageA","StorageParameters","--rac-check-assumptions","--specs-path=test/racHansStorage","--nullable-by-default");
    	rac = null;
    }

    @Test
    public void racHansStorageB() {
        expectedRACExit = 0;
    	helpRac("test/racHansStorageB/StorageParameters.java","test/racHansStorageB","StorageParameters","--rac-check-assumptions","--specs-path=test/racHansStorageB");
    	rac = null;
    }

    @Test // Bug in that some annotations had to be in the .java file, not the .jml, fixed
    public void racHansStorageC() {
        expectedRACExit = 0;
    	helpRac("test/racHansStorageC/StorageParameters.java","test/racHansStorageC","StorageParameters","--rac-check-assumptions","--specs-path=test/racHansStorageC");
    	rac = null;
    }

    @Test  // Bug in that import statements must be in .java files, not .jml // FIXME - partially fixed - .jml imports are merged into .java imports
    public void racHansStorageD() {
        expectedRACExit = 0;
    	helpRac("test/racHansStorageD/StorageParameters.java","test/racHansStorageD","StorageParameters","--rac-check-assumptions","--specs-path=test/racHansStorageD");
    	rac = null;
    }
    
    @Test
    public void racNoGhostField() {
        helpCompileRun("Magic","-jmltesting");
    }
    
    @Test public void gitbug500c() {
        helpCompileOnly("--rac-missing-model-rep=skip");  // Just RAC compilation - did have a RAC compile crash
    }

    @Test public void gitbug500d() {
        helpRac("test/gitbug500c", "test/gitbug500d", null, "--rac-missing-model-rep=zero");  // Just RAC compilation - RAC compile crash
    }

    @Test public void gitbug529() {
        //helpCompileOnly();  // Just RAC compilation  // FIXME - try running also
        helpCompileRun("T");
    }

    @Test
    public void gitbug600() {
        expectedExit = 0;
        helpCompileOnly("--rac-check-assumptions","--rac-precondition-entry");
    }
    
    @Test
    public void gitbug532() {
        helpCompileRun("Big","--no-rac-check-assumptions");
    }

    @Test
    public void gitbug532a() {
        helpCompileRun("Big");
    }

    @Test
    public void gitbug533() {
        helpCompileRun("TestSum","--rac-check-assumptions");
    }

    @Test
    public void gitbug533a() {
        helpCompileRun("TestSum");
    }

    @Test
    public void gitbug534() {
        helpCompileRun("S");
    }

    @Test
    public void gitbug536() {
        helpCompileRun("Test536","-code-math=safe","-spec-math=safe","--no-rac-check-assumptions");
    }

    @Test
    public void gitbug536a() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug536","test/gitbug536a","Test536","-code-math=safe","-spec-math=bigint");
    }

    @Test
    public void gitbug542() {
        helpCompileRun("Test542");
    }

    @Test
    public void gitbug542a() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug542","test/gitbug542a","Test542","--spec-math=java");
    }

    @Test
    public void gitbug542b() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug542","test/gitbug542b","Test542","--spec-math=safe");
    }

    @Test
    public void gitbug542c() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug542","test/gitbug542c","Test542","--spec-math=bigint");
    }

    @Test
    public void gitbug547() {
        helpCompileRun("Test547");
    }

    @Test
    public void gitbug547a() {
        expectedExit = 1;
        expectedRACExit = 0;
        helpCompileRun("Test547");
    }

    @Test
    public void gitbug547b() {
        expectedExit = 1;
        helpCompileRun("Test547");
    }

    @Test
    public void gitbug547c() {
        helpCompileRun("Test547");
    }

    @Test
    public void gitbug547d() {
        helpCompileRun("Test547");
    }

    @Test
    public void gitbug548rac() {
        helpCompileRun("Test", "--rac-missing-model-rep=fail");
    }

    @Test
    public void gitbug548racB() {
        helpCompileRun("Test", "--rac-missing-model-rep=fail");
    }

    @Test
    public void gitbug578() {
        helpCompileRun("Test");
    }

    @Test // model fields must not become class-file fields (invalid in an interface)
    public void gitbug584() {
        helpCompileRun("AClass");
    }

    @Test
    public void gitbug584a() {
        helpRac("test/gitbug584", "test/gitbug584a", "AClass", "--rac-missing-model-rep=zero");
    }

    @Test
    public void gitbug584b() {
        helpRac("test/gitbug584", "test/gitbug584b", "AClass", "--rac-missing-model-rep=fail");
    }

    @Test
    public void gitbug599() {
        helpCompileRun("Prime");
    }

    @Test
    public void gitbug627a() {
        helpCompileRun("Test");
    }

    @Test
    public void gitbug688racA() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug688","test/gitbug688racA","DayTimeMain","-spec-math=bigint");
    }

    @Test
    public void gitbug688racB() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug688","test/gitbug688racB","DayTimeMain","-spec-math=safe");
    }

    @Test
    public void gitbug688racC() {
        runrac = true;
        expectedRACExit = 0;
        helpRac("test/gitbug688","test/gitbug688racC","DayTimeMain","-spec-math=java");
    }

    @Test
    public void gitbug807() {
        helpCompileRun("Foo","-Xlint:none");
    }

    // Not supported by RAC: the range of the inner \exists gives no bound for z2 (the bound is in the body),
    // so RAC notes that it does not check the clause (#1151); gitbug766a is the supported form
    @Test
    public void gitbug766() {
        helpCompileOnly();
    }

    @Test
    public void gitbug766a() {
        helpCompileRun("Test");
    }

    @Test
    public void gitbug809() {
        runrac = false;  // FIXME - why not run
        helpCompileRun("Parent");
    }
    
    @Test
    public void gitbug860() {
        // The bug produces error output
        helpCompileRun("Test");
    }
    
    // An out-of-range cast in a static constant initializer (#861); java code math does not check casts
    @Test
    public void gitbug861() {
        helpCompileRun("Test", "--code-math=safe");
    }

    @Test
    public void gitbug885() {
        helpCompileOnly();
    }

    @Test
    public void gitbug932() {
        helpCompileRun("M");
    }

    @Test
    public void gitbug932a() {
        helpCompileRun("M");
    }

    @Test
    public void sfbug413() {
        helpCompileRun("Main");
    }

    @Test
    public void sfbug402() {
        runrac = false; // FIXME - why false
        helpCompileRun("Main","--rac-missing-model-rep=zero");
    }

    @Test
    public void sfbug420() {
        helpCompileRun("stack.StackImpl");
    }

    @Test
    public void sfbug396() {
        runrac = false; // FIXME - why false
        helpCompileRun("Main");
    }

    @Test
    public void gitbug1000rac() {
        // \max and \min with an empty range are reported as not defined
        helpCompileRun("MinMaxRac");
    }

    @Test @Ignore // not a complete program; appears to be an abandoned demo
    public void racRM1() {
        helpCompileRun("MaxSumArray","-code-math=java","-spec-math=java");
    }

    @Test @Ignore // not a complete program; appears to be an abandoned demo
    public void racRM1a() {
        expectedRACExit = 0;
        helpRac("test/racRM1","test/racRM1","MaxSumArray","-code-math=safe","-spec-math=bigint");
    }

    @Test @Ignore // not a complete program; appears to be an abandoned demo
    public void racRM2() {
        helpCompileRun("MaxSumArray","-code-math=java","-spec-math=java");
    }

    @Test @Ignore // not a complete program; appears to be an abandoned demo
    public void racRM2a() {
        expectedRACExit = 0;
        helpRac("test/racRM2","test/racRM2","MaxSumArray","-code-math=safe","-spec-math=bigint");
    }
    
    @Test
    public void record1() {
        helpCompileRun("RR");
    }
    
    @Test
    public void returnNullity() {
        helpCompileRun("ReturnNullable");
    }

    @Test
    public void gitbug1279() {
        // Refining statement specifications: requires, ensures and the abrupt-exit clauses are checked (#1279)
        helpCompileRun("Exits");
    }

    @Test
    public void gitbug1339() {
        // A lambda initializing a non-null field is emitted once, so the class loads (#1339)
        helpCompileRun("H1");
    }

    @Test
    public void gitbug1338() {
        // JML statements in lambda bodies are checked, refining statements included (#1338, #1285)
        helpCompileRun("L");
    }

    @Test
    public void gitbug1517() {
        // Postconditions about an argument that is a lambda or method reference (#1517)
        helpCompileRun("Args");
    }

    // The program of gitbug1207, at runtime
    @Test
    public void gitbug1207_rac() {
        helpRac("test/gitbug1207", "test/gitbug1207_rac", "Test");
    }

    // As gitbug1431, at runtime
    @Test
    public void gitbug1431_rac() {
        helpCompileRun("Test");
    }

    // As gitbug1431_lines, at runtime
    @Test
    public void gitbug1431_lines_rac() {
        helpCompileRun("Test");
    }

    // As gitbug1440, at runtime
    @Test
    public void gitbug1440_rac() {
        helpCompileRun("Test");
    }

    @Test
    public void recommendsRac() {
        // As recommendsE, at runtime
        helpCompileRun("Test");
    }

    @Test
    public void gitbug1350rac() {
        // The postconditions of Arrays.sort hold at runtime (#1350)
        helpCompileRun("A");
    }

    @Test
    public void gitbug1350rac_objects() {
        // Sorting objects, and \typeof of an expression whose type is a type variable (#1350)
        helpCompileRun("A");
    }

    @Test
    public void gitbug1380rac() {
        // A pure method may not throw unless its signals_only says so (#1380)
        helpCompileRun("P");
    }

    @Test
    public void gitbug1382() {
        // The target of a set statement does not guard the bad-cast check of its right-hand side (#1382)
        helpCompileRun("U", "--rac-java-checks");
    }

    @Test
    public void gitbug1368() {
        // A bad cast in JML: UndefinedBadCast is reported (#1368), then the ClassCastException (#1429)
        helpCompileRun("U", "--rac-java-checks");
    }

    @Test
    public void gitbug1368_nojavachecks() {
        // Without --rac-java-checks only the ClassCastException is reported (#1368, #1429)
        helpCompileRun("U", "--no-rac-java-checks");
    }

    @Test
    public void gitbug1343() {
        // A switch expression leaves after its yield; an enum one without default is exhaustive (#1343)
        helpCompileRun("W2");
    }

    @Test
    public void gitbug1288() {
        // A refining statement spec as an unbraced branch or loop body takes no further statement (#1288)
        helpCompileRun("Branches");
    }

    @Test
    public void gitbug1019() {
        // Constant expressions with converted operands (e.g. Long.MIN_VALUE + 49) evaluate as javac does (#1019)
        helpCompileRun("ConstExpr");
    }

    @Test
    public void gitbug1012() {
        // Inner classes: enclosing-class fields and invariants belong to Outer.this (#1012)
        helpCompileRun("InnerInv");
    }

    @Test
    public void gitbug1018rac() {
        // Casts to integral types narrow as Java does, also from \bigint; char is unsigned (#1018)
        helpCompileRun("Narrow");
    }

    @Test
    public void gitbug947() {
        // A non_null local with a RUNTIME type annotation, unused after its declaration (#947)
        helpCompileRun("RuntimeAnno");
    }
    
    // Only these two textBlock tests have main methods (FIXME - is that OK?)
    @Test
    public void textBlock4() {
        helpCompileRun("Test");
    }
    
    @Test
    public void textBlock4b() {
        helpCompileRun("Test");
    }
    
    @Test
    public void choosex() {
        helpCompileRun("Demo");
    }
    
    @Test
    public void racprinting() {
        helpCompileRun("PR", "--rac-java-checks");
    }
    
    @Test
    public void racbehaviors() {
        helpCompileRun("Behaviors");
    }
    
    @Test
    public void byteQuant() {
        helpCompileRun("Test");
    }
    
    @Test
    public void termination() {
        helpCompileRun("Termination");
    }
    
    @Test
    public void terminationBad() {
        helpCompileRun("Test");
    }
    
    @Test
    public void gitbug862() {
        helpCompileRun("Test");
    }
    
    @Test
    public void gitbug864() {
        helpCompileRun("ListUtils");
    }
    
    @Test
    public void gitbug865() {
        helpCompileOnly("--warn=missing-measured-by");
    }
    
    @Test
    public void gitbug866() {
        helpCompileRun("ConsecutiveChecker");
    }
    
    @Test
    public void gitbug872() {
        helpCompileRun("BitRotator");
    }
    
    @Test
    public void gitbug873() {
        helpCompileRun("StringUtils");
    }
    
    @Test
    public void gitbug874() {
        helpCompileRun("SequenceUtilsTest");
    }
    
    @Test
    public void gitbug875() {
        helpCompileRun("TestSets");
    }
    
    @Test
    public void gitbug940() {
        helpCompileRun("Test");
    }
    
    @Test
    public void gitbug950() {
        helpCompileRun("p.Test");
        Assert.assertTrue(new java.io.File(outdir + "/module-info.class").exists());
    }

    @Test
    public void gitbug953() {
        helpCompileOnly();
    }
    
    @Test
    public void invariantsClauseRac() {
        // The 'invariants' method clause is checked by RAC as default invariants are (#651)
        helpCompileRun("T");
    }

    @Test
    public void gitbug1105rac() {
        // Field objects' invariants are checked on leaving a method (#1105)
        helpCompileRun("R");
    }

    @Test
    public void gitbug1218() {
        // A binary class's call-site clauses naming fields inaccessible to the caller are skipped with a warning
        // p.A is a binary class: compiled here with plain javac; its specs are in specs/p/A.jml
        String bin = setupOutdir() + "-bin";
        int ex = javax.tools.ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", bin, "test/gitbug1218/bin-src/p/A.java");
        if (ex != 0) fail("javac failed on bin-src/p/A.java");
        rac = new String[]{jdk, "-ea", "-classpath", outdir + z + bin, null};
        helpRac("test/gitbug1218/q", "test/gitbug1218", "q.B",
                "-cp", bin, "--specs-path", "test/gitbug1218/specs");
    }

    @Test
    public void gitbug1156rac() {
        // A pure constructor does not check its own class's static invariants, so <clinit> may call it (#1156)
        helpCompileRun("R");
    }

    @Test
    public void gitbug1156rac2() {
        // A pure (here implicit) constructor does not check its class's non-null static fields (#1156)
        helpCompileRun("DM");
    }

    @Test
    public void racInvariantAccess() {
        // Library invariants naming members inaccessible to the caller are not inlined by RAC
        helpCompileRun("Main");
    }

    @Test
    public void invariantsClauseRacNoAssume() {
        // As invariantsClauseRac, but assumed invariants are not checked (#651)
        helpRac("test/invariantsClauseRac", "test/invariantsClauseRacNoAssume", "T", "--rac-check-assumptions=false");
    }

    @Test
    public void textRac() {
        helpCompileRun("BL");
    }

    // .jml field initializers (#774), checked at the end of initialization
    @Test
    public void gitbug774() {
        helpRac("test/gitbug774/A.java", "test/gitbug774", "A", "--specs-path=test/gitbug774");
    }

    @Test
    public void gitbug774a() {
        helpRac("test/gitbug774a/A.java", "test/gitbug774a", "A", "--specs-path=test/gitbug774a");
    }

    // Without --rac-java-checks, RAC does not check that the .jml initializer is defined: the program
    // stops with the Java exception. Safe spec math keeps runtime-library frames out of the trace.
    @Test
    public void gitbug774c() {
        expectedRACExit = 1;
        helpRac("test/gitbug774c/A.java", "test/gitbug774c", "A", "--specs-path=test/gitbug774c", "--spec-math=safe");
    }

    // An exception thrown by static initialization is reported (ExceptionInInitializer) before it propagates (#1152)
    @Test
    public void gitbug1152() {
        helpRac("test/gitbug1152/A.java", "test/gitbug1152", "A");
    }

    // An Error thrown under RAC propagates unchanged (#1191)
    @Test
    public void gitbug1191() {
        helpRac("test/gitbug1191/A.java", "test/gitbug1191", "A");
    }

    @Test
    public void gitbug905() {
        helpRac("test/gitbug905/A.java", "test/gitbug905", "A");
    }

    @Test
    public void gitbug774d() {
        helpRac("test/gitbug774d/A.java", "test/gitbug774d", "A", "--specs-path=test/gitbug774d");
    }

    @Test
    public void gitbug774f() {
        helpRac("test/gitbug774f/A.java", "test/gitbug774f", "A", "--specs-path=test/gitbug774f", "--spec-math=safe");
    }

    // \real 0.0 and -0.0 are equal (#1189)
    @Test
    public void gitbug1189() {
        helpRac("test/gitbug1189/A.java", "test/gitbug1189", "A");
    }

    // A quantifier RAC cannot bound skips its clause rather than taking a stale value (#1151)
    @Test
    public void gitbug1151() {
        helpRac("test/gitbug1151/A.java", "test/gitbug1151", "A");
    }

    // Shifts mask the distance and wrap, as Java does; safe math reports an out-of-range distance (#1139)
    @Test
    public void gitbug1139() {
        helpRac("test/gitbug1139/A.java", "test/gitbug1139", "A");
    }

    // A ghost field whose initializer RAC cannot translate does not crash code generation (#1203)
    @Test
    public void gitbug1203() {
        helpRac("test/gitbug1203/A.java", "test/gitbug1203", "A");
    }

    // Conversions among \\bigint, \\real, primitives, wrappers and BigInteger, as javac converts (#1298)
    @Test
    public void gitbug1298() {
        helpRac("test/gitbug1298/A.java", "test/gitbug1298", "A");
    }

    // A qualified super call is not dynamically dispatched (#1129)
    @Test
    public void gitbug1129_rac() {
        helpRac("test/gitbug1129_rac", "test/gitbug1129_rac", "R");
    }

    // A ghost initialized from a model field with no representation (#1195)
    @Test
    public void gitbug1195() {
        expectedRACExit = 1;
        helpRac("test/gitbug1195", "test/gitbug1195", "A");
    }

    @Test
    public void gitbug1195_zero() {
        helpRac("test/gitbug1195", "test/gitbug1195/zero", "A", "--rac-missing-model-rep=zero");
    }

    // A call to a method specified by a model program (#1206)
    @Test
    public void gitbug1206rac() {
        helpRac("test/gitbug1206rac/A.java", "test/gitbug1206rac", "A");
    }

    // A call to an inline method runs the method once and checks its specs, without inlining the body (#1211)
    @Test
    public void gitbug1211() {
        helpRac("test/gitbug1211/A.java", "test/gitbug1211", "A");
    }

    // Invariant and initially clauses that RAC cannot translate made the program hang (#1213)
    @Test
    public void gitbug1213() {
        helpCompileRun("F");
    }

    // An untranslatable quantifier in a conditional expression is reported and skipped (#1214)
    @Test
    public void gitbug1214() {
        helpRac("test/gitbug1214/A.java", "test/gitbug1214", "A");
    }

    // A postcondition conjoining \fresh with another condition is reported and skipped, not a crash (#1223)
    @Test
    public void gitbug1223() {
        helpRac("test/gitbug1223/F.java", "test/gitbug1223", "F");
    }

    // \invariant_for calls the invariant methods, so a recursive invariant is checked along a list (#1212)
    @Test
    public void gitbug1212rac() {
        helpRac("test/gitbug1212rac/A.java", "test/gitbug1212rac", "A");
    }

    // RAC with non-pure equals: library calls of equals run; Object's self case is checked (#8)
    @Test
    public void gitbug8rac() {
        helpRac("test/gitbug8rac/A.java", "test/gitbug8rac", "A");
    }

    // A null argument for a formal nullable in an overridden method is allowed; otherwise the formal is named (#1066)
    @Test
    public void gitbug1066() {
        helpRac("test/gitbug1066/A.java", "test/gitbug1066", "A");
    }

    // \lockset.contains and \lockset[] are checked with Thread.holdsLock (#117)
    @Test
    public void gitbug117_rac() {
        helpRac("test/gitbug117_rac/A.java", "test/gitbug117_rac", "A");
    }

    // A signals clause reading a model field without a representation is skipped, at exit and at a call; so is the
    // implicit non-null check of such a field (#1387)
    @Test
    public void gitbug1387() {
        helpRac("test/gitbug1387/A.java", "test/gitbug1387", "A", "--rac-missing-model-rep=skip");
    }

    @Test
    public void gitbug1395() {
        // A requires clause whose right-hand part of &&, || or ?: reads a model field without a representation is
        // skipped as a whole, with no compiler abort or bogus precondition report (#1395)
        // p.L is a binary class: compiled here with plain javac; its specs are in specs/p/L.jml
        String bin = setupOutdir() + "-bin";
        int ex = javax.tools.ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-d", bin, "test/gitbug1395/bin-src/p/L.java");
        if (ex != 0) fail("javac failed on bin-src/p/L.java");
        rac = new String[]{jdk, "-ea", "-classpath", outdir + z + bin, null};
        helpRac("test/gitbug1395/q", "test/gitbug1395", "q.V",
                "-cp", bin, "--specs-path", "test/gitbug1395/specs");
    }

    // A specification case whose requires clause is skipped (model field without a representation) is not checked;
    // its other requires clauses still count for the method's precondition (#1396)
    @Test
    public void gitbug1396() {
        helpRac("test/gitbug1396/A.java", "test/gitbug1396", "A", "--rac-missing-model-rep=skip");
    }

    // Library methods whose precondition cannot be evaluated by RAC, or that throw exceptions on purpose (#1353)
    @Test
    public void gitbug1353_rac() {
        helpRac("test/gitbug1353_rac/TestJava.java", "test/gitbug1353_rac", "TestJava");
    }

    // A code case is checked at a call only if the receiver's class does not override the method (#1256, #1263)
    @Test
    public void gitbug1256_rac() {
        helpRac("test/gitbug1256_rac/TestJava.java", "test/gitbug1256_rac", "TestJava");
    }

    // The guard of a code case is independent of the other cases, also with a non-null parameter (#1487)
    @Test
    public void gitbug1487_rac() {
        helpRac("test/gitbug1487_rac/TestJava.java", "test/gitbug1487_rac", "TestJava");
    }

    // Object.hashCode's case for an exact Object is not checked for an overriding class (#1263)
    @Test
    public void gitbug1263_rac() {
        helpRac("test/gitbug1263_rac/TestJava.java", "test/gitbug1263_rac", "TestJava");
    }

    // A specification case whose precondition is literally false at a call is skipped, with its old clauses
    @Test
    public void racOldFalsePrecondition() {
        helpRac("test/racOldFalsePrecondition/TestJava.java", "test/racOldFalsePrecondition", "TestJava");
    }

    // Object's methods called on a receiver whose static type is an interface (#1378)
    @Test
    public void gitbug1378_rac() {
        helpRac("test/gitbug1378_rac/TestJava.java", "test/gitbug1378_rac", "TestJava");
    }

    // As gitbug1457, at runtime
    @Test
    public void gitbug1457_rac() {
        helpRac("test/gitbug1457_rac/TestJava.java", "test/gitbug1457_rac", "TestJava");
    }

    // As gitbug1457_throwable, at runtime
    @Test
    public void gitbug1457_throwable_rac() {
        helpRac("test/gitbug1457_throwable_rac/TestJava.java", "test/gitbug1457_throwable_rac", "TestJava");
    }

    // An exception thrown while evaluating JML is reported and does not reach the program (#1429)
    @Test
    public void gitbug1429() {
        helpRac("test/gitbug1429/A.java", "test/gitbug1429", "A");
    }

    // As gitbug1429, for Errors
    @Test
    public void gitbug1429errors() {
        helpRac("test/gitbug1429errors/B.java", "test/gitbug1429errors", "B");
    }

    @Test
    public void gitbug1429errors_exception() {
        setRacMode("exception");
        helpRac("test/gitbug1429errors/B.java", "test/gitbug1429errors/exception", "B");
    }

    @Test
    public void gitbug1429errors_assertionerror() {
        setRacMode("assertionerror");
        helpRac("test/gitbug1429errors/B.java", "test/gitbug1429errors/assertionerror", "B");
    }

    @Test
    public void gitbug1429errors_javaassert() {
        setRacMode("javaassert");
        helpRac("test/gitbug1429errors/B.java", "test/gitbug1429errors/javaassert", "B");
    }

    // RAC does not evaluate frames: assignable and loop_writes clauses with undefined expressions
    @Test
    public void gitbug1429frames() {
        helpRac("test/gitbug1429frames/F.java", "test/gitbug1429frames", "F");
    }

    // As gitbug1429frames, with well-definedness checks, which crashed the compiler (#1445)
    @Test
    public void gitbug1445() {
        helpRac("test/gitbug1429frames/F.java", "test/gitbug1429frames/checks", "F", "--rac-java-checks");
    }

    // Failed well-definedness checks are treated as exceptions from evaluating JML are
    @Test
    public void gitbug1429checks() {
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks", "C", "--rac-java-checks");
    }

    @Test
    public void gitbug1429checks_showstack() {
        setRacMode("showstack");
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks/showstack", "C", "--rac-java-checks");
    }

    @Test
    public void gitbug1429checks_exception() {
        setRacMode("exception");
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks/exception", "C", "--rac-java-checks");
    }

    @Test
    public void gitbug1429checks_assertionerror() {
        setRacMode("assertionerror");
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks/assertionerror", "C", "--rac-java-checks");
    }

    @Test
    public void gitbug1429checks_javaassert() {
        setRacMode("javaassert");
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks/javaassert", "C", "--rac-java-checks");
    }

    @Test
    public void gitbug1429checks_compiled() {
        helpRac("test/gitbug1429checks/C.java", "test/gitbug1429checks/compiled", "C", "--rac-java-checks", "--rac-compile-to-java-assert");
    }

    /** Sets how the program reports assertion failures (property org.jmlspecs.openjml.rac) */
    private void setRacMode(String mode) {
        rac = new String[]{jdk, "-ea", "-esa", "-Dorg.jmlspecs.openjml.rac=" + mode, "-classpath", setupOutdir(), null};
    }

    // Library specs' preconditions allow calls that are legal in Java (#1360)
    @Test
    public void gitbug1360_rac() {
        helpRac("test/gitbug1360_rac/A.java", "test/gitbug1360_rac", "A");
    }

    // RAC skips statements and clauses that read a model field without a representation, with no compiler abort (#1098)
    @Test
    public void gitbug1098() {
        helpRac("test/gitbug1098/A.java", "test/gitbug1098", "A", "--rac-missing-model-rep=skip");
    }

    @Test
    public void gitbug1098_indirect() {
        helpRac("test/gitbug1098_indirect", "test/gitbug1098_indirect", "A", "--rac-missing-model-rep=skip");
    }

    // Whether a clause is skipped depends on the object, not on the static type of the receiver
    @Test
    public void gitbug1098_dispatch() {
        helpRac("test/gitbug1098_dispatch", "test/gitbug1098_dispatch", "A", "--rac-missing-model-rep=skip");
    }

    @Test
    public void gitbug1098_dispatchZero() {
        helpRac("test/gitbug1098_dispatch", "test/gitbug1098_dispatchZero", "A", "--rac-missing-model-rep=zero");
    }

    @Test
    public void gitbug1098_dispatchFail() {
        helpRac("test/gitbug1098_dispatch", "test/gitbug1098_dispatchFail", "A"); // the default
    }

    @Test
    public void gitbug1488_case() {
        helpRac("test/gitbug1488_case", "test/gitbug1488_case", "A");
    }

    // Model fields declared only in library specs: reported for the user's clauses and for those of the library specs,
    // here in test/gitbug1488_lib/specs, since the actual library specs mark such clauses //-RAC@
    @Test
    public void gitbug1488_lib() {
        helpRac("test/gitbug1488_lib", "test/gitbug1488_lib", "A", "--specs-path", "test/gitbug1488_lib/specs" + z + specsdir);
    }

    // Model fields of final library classes, with a represents clause in the library specs
    @Test
    public void gitbug1488_represents() {
        helpRac("test/gitbug1488_represents", "test/gitbug1488_represents", "A");
    }

    // Boolean's model field theBoolean, and the library clauses that use it
    @Test
    public void gitbug1548() {
        helpRac("test/gitbug1548", "test/gitbug1548", "A");
    }

    @Test
    public void gitbug1488_libSkip() {
        helpRac("test/gitbug1488_lib", "test/gitbug1488_libSkip", "A", "--rac-missing-model-rep=skip",
                "--specs-path", "test/gitbug1488_lib/specs" + z + specsdir);
    }

    // A non-null field or method has no zero-equivalent value
    @Test
    public void gitbug1098_zero() {
        expectedRACExit = 1;
        helpRac("test/gitbug1098_zero", "test/gitbug1098_zero", "A", "--rac-missing-model-rep=zero");
    }

    // Indirect uses of a model field without a representation
    @Test
    public void gitbug1098_members() {
        helpRac("test/gitbug1098_members", "test/gitbug1098_members", "A", "--rac-missing-model-rep=skip");
    }

    @Test
    public void gitbug1098_membersFail() {
        helpRac("test/gitbug1098_members", "test/gitbug1098_membersFail", "A"); // the default
    }

    // Model methods without a body are treated like model fields without a representation
    @Test
    public void gitbug1098_methods() {
        expectedRACExit = 1;
        helpRac("test/gitbug1098_methods", "test/gitbug1098_methods", "A", "--rac-missing-model-rep=skip");
    }

    @Test
    public void gitbug1098_methodsZero() {
        helpRac("test/gitbug1098_methods", "test/gitbug1098_methodsZero", "A", "--rac-missing-model-rep=zero");
    }

    @Test
    public void gitbug1098_methodsFail() {
        expectedRACExit = 1;
        helpRac("test/gitbug1098_methods", "test/gitbug1098_methodsFail", "A"); // the default
    }

    // Stream programs compile and run with no warnings: specs that use model fields are not for RAC
    @Test
    public void racStreamSpecs() {
        helpRac("test/racStreamSpecs/A.java", "test/racStreamSpecs", "A");
    }

    // A call of a method whose assignable or accessible clause computes with a.length or a qualified field (#1437)
    @Test
    public void gitbug1437() {
        helpRac("test/gitbug1437/Test.java", "test/gitbug1437", "Test");
    }

    // Library model methods, which have no executable code, in preconditions of constructors and in statements (#1428)
    @Test
    public void gitbug1428() {
        helpRac("test/gitbug1428/Test.java", "test/gitbug1428", "Test");
    }

    // loop_writes clauses, which RAC does not evaluate, on each kind of loop (#1429)
    @Test
    public void gitbug1429loops() {
        helpRac("test/gitbug1429loops/LoopFrames.java", "test/gitbug1429loops", "LoopFrames");
    }

    // Inherited specifications that name the enclosing instance of a superclass declared in another class (#1454)
    @Test
    public void gitbug1454() {
        helpRac("test/gitbug1454/TestJava.java", "test/gitbug1454", "TestJava");
    }

    // For-each loops check each element read into a non-null variable (#1379)
    @Test
    public void gitbug1379_rac() {
        helpRac("test/gitbug1379_rac/Test.java", "test/gitbug1379_rac", "Test");
    }

    // For-each loops over Iterables whose own type arguments are not those of Iterable (#1379)
    @Test
    public void gitbug1379_types() {
        helpRac("test/gitbug1379_types/Test.java", "test/gitbug1379_types", "Test");
    }

    // Arrays converted to a type with non-null elements are checked for null elements (#1379)
    @Test
    public void gitbug1379_elements() {
        helpRac("test/gitbug1379_elements/Test.java", "test/gitbug1379_elements", "Test");
    }

    // \nonnullelements of arrays whose element type is parameterized (#1481)
    @Test
    public void gitbug1481() {
        helpRac("test/gitbug1481/Test.java", "test/gitbug1481", "Test");
    }

    // Array initializers and declarations of 1 to 3 dimensions; also an ESC test in escfiles3 (#1379)
    @Test
    public void gitbug1379_dims() {
        helpRac("test/gitbug1379_dims/TestJava.java", "test/gitbug1379_dims", "TestJava");
    }

    // Local and anonymous classes with field initializers and initializer blocks (#1459)
    @Test
    public void gitbug1459() {
        helpRac("test/gitbug1459/TestJava.java", "test/gitbug1459", "TestJava");
    }

    // The specifications of a method whose body declares such a class are checked (#1459)
    @Test
    public void gitbug1459_specs() {
        helpRac("test/gitbug1459_specs/TestJava.java", "test/gitbug1459_specs", "TestJava");
    }

    // skiprac and @SkipRac on each kind of method and class
    @Test
    public void skipRac() {
        helpRac("test/skipRac/Test.java", "test/skipRac", "Test");
    }

    // skiprac in @Options, turned off again in inner scopes
    @Test
    public void skipOptions() {
        helpRac("test/skipOptions/Test.java", "test/skipOptions", "Test");
    }

    // skiprac in a .jml file
    @Test
    public void skipJml() {
        helpRac("test/skipJml/Test.java", "test/skipJml", "Test", "--specs-path=test/skipJml:../../Specs/specs");
    }

    // The variable of a signals clause of a method in another class, at a call and inherited by an override (#1464)
    @Test
    public void gitbug1464() {
        helpRac("test/gitbug1464/TestJava.java", "test/gitbug1464", "TestJava");
    }

    // Calls of signature-polymorphic methods; also an ESC test in escfiles3 (#1543)
    @Test
    public void gitbug1543() {
        helpRac("test/gitbug1543/TestJava.java", "test/gitbug1543", "TestJava");
    }

    // \nonnullelements of the built-in types \seq, \array, \set and \map (#1361)
    @Test
    public void gitbug1361_rac() {
        helpRac("test/gitbug1361_rac/Test.java", "test/gitbug1361_rac", "Test");
    }

    // An anonymous class in a field initializer uses members of the enclosing instance by their simple names (#1344)
    @Test
    public void gitbug1344() {
        helpRac("test/gitbug1344/TestJava.java", "test/gitbug1344", "TestJava");
    }

    // A method containing a class whose method inherits the same specification cases (#1529)
    @Test
    public void gitbug1529() {
        helpRac("test/gitbug1529/TestJava.java", "test/gitbug1529", "TestJava");
    }

    // Refining statements with a signals clause in initializer blocks and field initializers (#1515)
    @Test
    public void gitbug1515() {
        helpRac("test/gitbug1515/TestJava.java", "test/gitbug1515", "TestJava");
    }

    // Refining statements with a signals clause in anonymous, local and member classes (#1516)
    @Test
    public void gitbug1516() {
        helpRac("test/gitbug1516/TestJava.java", "test/gitbug1516", "TestJava");
    }

    // An anonymous class created with a qualifier: p.new A(...) {...} (#1500)
    @Test
    public void gitbug1500() {
        helpRac("test/gitbug1500/TestJava.java", "test/gitbug1500", "TestJava");
    }

    // The superclass constructor's specification at the creation of an anonymous object (#1239)
    @Test
    public void gitbug1239_rac() {
        helpRac("test/gitbug1239_rac/TestJava.java", "test/gitbug1239_rac", "TestJava");
    }

    // Varargs constructors (#1546)
    @Test
    public void gitbug1546_rac() {
        helpRac("test/gitbug1546_rac/TestJava.java", "test/gitbug1546_rac", "TestJava");
    }
}
