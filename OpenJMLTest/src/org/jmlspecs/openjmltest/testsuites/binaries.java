package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Ignore;
import org.junit.Test;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class binaries extends TCBase {

    /** Tests that a system spec file is loaded from mock files - though this has no error reports to be sure it happened*/
    @Test
    public void testBinary() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; //@ model class VVV{}\n public class File implements Serializable, Comparable<File> { \n//@model static public class TTT {} \n /*@ spec_pure */ public boolean isAbsolute(); }");
        helpTCText("A.java",
                """
                 class A {
                    java.io.File file;
                }
                """
        );
    }

    /** Tests that a system spec file with an unmatched Java method is errored */
    @Test
    public void testBinary2() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; //@ model class VVV{ static int i; }\n" +
                "public class File  implements Serializable, Comparable<File> { \n" +
                " public void m() {  }\n" +
                "//@ model static class TTT { static int j; } " +
                "\n /*@ spec_pure */ public boolean isAbsolute(); }");
        helpTCText("A.java",
                """
                 class A {
                    java.io.File file;
                }
                """
                ,"/$A/java/io/File.jml:3: error: There is no binary method to match this Java declaration in the specification file: java.io.File.m",14
        );
    }

    /** Tests that a system spec file with an matched Java method is checked */
    @Test
    public void testBinary2a() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; //@ model class VVV{ static int i; }\n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                " public void exists() { /*@ assert true; assume true; */ }\n" +
                "//@ model static class TTT { static int j; } " +
                "\n /*@ spec_pure */ public boolean isAbsolute(); }");
        helpTCText("A.java",
                """
                 class A {
                    java.io.File file;
                }
                """
                // FIXME - different order in Java7 and Java8
                ,"/$A/java/io/File.jml:3: error: The return types of method java.io.File.exists() are different in the specification and java files: void vs. boolean",9
                ,"/$A/java/io/File.jml:3: error: The specification of the method java.io.File.exists() must not have a body",23
        );
    }

    /** A spec method whose parameter types differ from the only binary method with that name and arity is not matched to it (#1025) */
    @Test
    public void testBinary2b() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                " public boolean renameTo(String dest);\n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n");
        helpTCText("A.java",
                """
                 class A {
                    java.io.File file;
                }
                """
                ,"/$A/java/io/File.jml:3: error: There is no binary method to match this Java declaration in the specification file: java.io.File.renameTo\n      java.io.File has renameTo(java.io.File)",17
        );
    }

    /** Tests that model methods etc. in system spec files are actually checked */  // FIXME - not sure this should actually work - unlerss File is parsed by some other means, how would one know where VVV and TTT are
    @Test
    public void testBinary3() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; //@ model class VVV{ public static int i; }\n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "/*@ public invariant VVV.i; public invariant TTT.j; */ \n" +
                "//@ model public static class TTT { public static int j; } \n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n ");
        helpTCText("A.java",
                """
                class A {
                    java.io.File file;
                 public void m() { /*@ assert java.io.VVV.i; assume java.io.File.TTT.j; */ }
                }
                """
                // The duplicate of the first message is buried in OpenJDK -- we'll not try to improve it
                ,"/A.java:3: error: java.io.VVV is not public in java.io; cannot be accessed from outside package", 38
                ,"/A.java:3: error: java.io.VVV is not public in java.io; cannot be accessed from outside package", 38
                ,"/A.java:3: error: incompatible types: int cannot be converted to boolean",69
                ,"/$A/java/io/File.jml:3: error: incompatible types: int cannot be converted to boolean",25
                ,"/$A/java/io/File.jml:3: error: incompatible types: int cannot be converted to boolean",49
        );
    }

    /** Checks that a Java field in the spec file actually matches the binary; also various lookup tests */
    @Test
    public void testBinary4() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "  static public int j;\n" +
                "  //@ ghost static public int k; \n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n ");
        helpTCText("A.java",
                """
                import java.io.File; class A {
                    java.io.File file;
                 public void m() { boolean i = File.j; int ii = File.k;
                     boolean q = File.separatorChar;
                     /*@ assert java.io.File.j; assume java.io.File.k; */ }
                }
                """
                ,"/$A/java/io/File.jml:3: error: There is no binary field to match this declaration in the specification file: java.io.File.j",21
                ,"/A.java:3: error: cannot find symbol\n  symbol:   variable j\n  location: class java.io.File",36
                ,"/A.java:3: error: cannot find symbol\n  symbol:   variable k\n  location: class java.io.File",53
                ,"/A.java:4: error: incompatible types: char cannot be converted to boolean",22
                ,"/A.java:5: error: cannot find symbol\n  symbol:   variable j\n  location: class java.io.File",29
                ,"/A.java:5: error: incompatible types: int cannot be converted to boolean",52
        );
    }

    /** Checks that an extra Java class in a spec file is reported */
    @Test
    public void testBinary5() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n" +
                "class Extra {}\n");
        helpTCText("/A.java",
                """
                class A {
                    java.io.File file;
                }
                """
                ,"/$A/java/io/File.jml:4: error: There is no binary class to match this Java declaration in the specification file: java.io.Extra",1
        );
    }

    /** Checks the annotations of a spec file against those of the binary class (#1015):
     *  toURL() is @Deprecated in the binary, exists() is not */
    @Test
    public void testBinaryAnnotations() {
        expectedExit = 0;
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "  @Deprecated public java.net.URL toURL() throws java.net.MalformedURLException;\n" +
                "  @Deprecated public boolean exists();\n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n");
        helpTCText("/A.java",
                """
                class A {
                    boolean m(java.io.File file) { return file.exists(); }
                }
                """
                ,"/$A/java/io/File.jml:4: warning: [jml-lint] Specification method declaration contains an annotation that the Java declaration does not have: java.lang.Deprecated",3
        );
    }

    /** A model method with the signature of a binary method is an error (#1079) */
    @Test
    public void testBinaryModelDup() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "  //@ model public boolean exists();\n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n");
        helpTCText("/A.java",
                """
                class A {
                    java.io.File file;
                }
                """
                ,"/$A/java/io/File.jml:3: error: This JML method declaration conflicts with an existing binary method with the same signature: java.io.File.exists()",28
        );
    }

    /** ... also when the return types differ (#1079) */
    @Test
    public void testBinaryModelDupReturnType() {
        addMockFile("$A/java/io/File.jml",
                "package java.io; \n" +
                "public class File implements Serializable, Comparable<File> { \n" +
                "  //@ model public int exists();\n" +
                "/*@ spec_pure */ public boolean isAbsolute(); }\n");
        helpTCText("/A.java",
                """
                class A {
                    java.io.File file;
                }
                """
                ,"/$A/java/io/File.jml:3: error: This JML method declaration conflicts with an existing binary method with the same signature: java.io.File.exists()",24
        );
    }
}
