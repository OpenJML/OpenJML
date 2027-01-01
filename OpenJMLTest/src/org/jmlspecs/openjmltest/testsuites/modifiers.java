package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjml.JmlPretty;
import org.jmlspecs.openjmltest.TCBase;
import org.junit.*;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class modifiers extends TCBase {

    @Before
    public void setUp() throws Exception {
      super.setUp();
      addOptions("--no-require-white-space");
    }


    @Test public void testClassMods() {
        helpTCText("t/A.java",
                """
                package t;
                 /*@ pure */class A{}
                """
                );
    }

    @Test public void testClassMods2() {
        helpTCText("t/A.java",
                """
                package t;
                 /*@ helper */class A{}
                """,
                "/t/A.java:2: error: This JML modifier is not allowed for a type declaration", 6
                );
    }

    @Test public void testClassMods3() {
        helpTCText("t/A.java",
                """
                package t;
                  static class A{}
                """,
            "/t/A.java:2: error: modifier static not allowed here", 10);
    }

    @Test public void testClassMods4() {
        String s = "public class A{}";
        helpTCText("A.java",s);
    }

    @Test public void testClassMods5() {
        String s = "protected class A{}";
        helpTCText("A.java",s,
                "/A.java:1: error: modifier protected not allowed here",11
                );
    }

    @Test public void testClassMods6() {
        helpTCText("t/A.java",
                """
                package t;
                 /*@ pure pure */class A{}
                """
                ,"/t/A.java:2: error: modifier pure may not be repeated", 11
                ,"/t/A.java:2: error: Associated declaration: /t/A.java:2:", 6
                );
    }

    @Test public void testClassMods7() {
        helpTCText("t/A.java",
                """
                package t;
                 /*@ pure */public class A{}
                """
                );
    }

    @Test public void testClassMods8() {
        helpTCText("t/A.java",
                """
                package t;
                 public /*@ pure */class A{}
                """
                );
    }

    @Test public void testClassMods9() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public /*@ pure */ @Pure class A{}
                """,
                "/t/A.java:2: error: modifier pure may not be repeated", 21
                ,"/t/A.java:2: error: Associated declaration: /t/A.java:2:", 13
                );
    }

    /** Testing annotations without the import */
    @Test public void testClassMods10() {
        helpTCText("t/A.java",
                """
                package t;
                 public /*@ pure */ @Pure class A{}
                """,
                "/t/A.java:2: error: cannot find symbol\n  symbol: class Pure", 22
		);
    }

    @Test public void testClassMods11() {
        helpTCText("A.java",
                """
                \s
                 public /*@ helper */  class A{}
                """,
                "/A.java:2: error: This JML modifier is not allowed for a type declaration", 13);
    }

    @Test public void testClassMods12() {
        helpTCText("A.java",
                """
                \s
                 @Deprecated public class A{}
                """
                );
    }

    @Test public void testClassMods13() {
        helpTCText("A.java",
                """
                \s
                 //@ public model class A{}
                """
                );
    }

    @Test public void testClassMods13a() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 //@ public @Model class A{}
                """
                );
    }

    @Test public void testClassMods13b() {
        helpTCText("A.java",
                """
                \s
                 public /*@ model*/ class A{}
                """
                ,"/A.java:2: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A",13
                );
    }

    @Test public void testClassMods13c() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 public /*@ Model*/ class A{}
                """
                ,"/A.java:2: error: Unexpected or misspelled JML token: Model",13);
    }

    @Test public void testClassMods13d() { // No import, so cannot resolve Model
        helpTCText("A.java",
                """

                 //@ public @Model class A{}
                """
                ,"/A.java:2: error: cannot find symbol\n  symbol: class Model",14
                ,"/A.java:2: error: A method or type declaration within a JML annotation must be model: A", 20
                );
    }

    @Test public void testClassMods13e() { // No import, so cannot resolve Model
        helpTCText("A.java",
                """
                public @Model class A{}
                """
                ,"/A.java:1: error: cannot find symbol\n  symbol: class Model",9
                );
    }

    @Test public void testClassMods14() {
        helpTCText("A.java",
                """
                public class A{}
                 //@        ghost class B{}
                   class C{}
                """
                ,"/A.java:2: error: A method or type declaration within a JML annotation must be model: B",19
                ,"/A.java:2: error: This JML modifier is not allowed for a type declaration", 13
                );
    }

    @Test public void testClassMods14a() {
        helpTCText("A.java",
                """
                \s
                 public /*@ghost*/ class A{}
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a type declaration", 12
                );
    }

    @Test public void testClassMods14b() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 //@  @Ghost class B{}
                 public class A {}
                """
                ,"/A.java:2: error: A method or type declaration within a JML annotation must be model: B",14
                ,"/A.java:2: error: This JML modifier is not allowed for a type declaration", 7
                );
    }

    @Test public void testClassMods14c() {
        // Don't need the runtime path, since the @Ghost annotation is looked up on the classpath,
        // but this makes the compiler look for specs for Ghost as a binary class, and exercises a different
        // code path
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 public @Ghost class A{}
                """
        		,"/A.java:2: error: This JML modifier is not allowed for a type declaration", 9);
    }

    @Test public void testClassMods14d() {
        // Don't need the runtime path, since the @Ghost annotation is looked up on the classpath,
        // but this makes the compiler look for specs for Ghost as a binary class, and exercises a different
        // code path
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 public @Ghost class A{}
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a type declaration", 9
                );
    }

    @Test public void testClassMods15() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 public @NullableByDefault class A{}
                """
                );
    }

    @Test public void testClassMods15a() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                 public @NonNullByDefault class A{}
                """
                );
    }

    @Test public void testClassMods15b() {
        helpTCText("A.java","public /*@nullable_by_default*/ class A{}"
                );
    }

    @Test public void testClassMods15c() {
        helpTCText("A.java","public /*@non_null_by_default*/ class A{}"
                );
    }

    @Test public void testClassMods15d() {
        helpTCText("A.java","public /*@nullable_by_default non_null_by_default*/ class A{}"
                ,"/A.java:1: error: A declaration may not be both non_null_by_default and nullable_by_default",11
                ,"/A.java:1: error: Associated declaration: /A.java:1:", 31
                );
    }

    @Test public void testClassMods15e() {
        helpTCText("AAA.java",
                """
                import org.jmlspecs.annotation.*;
                 public @NonNullByDefault @NullableByDefault class AAA{}
                """
                ,"/AAA.java:2: error: A declaration may not be both non_null_by_default and nullable_by_default",9
                ,"/AAA.java:2: error: Associated declaration: /AAA.java:2:",27
                );
    }

    @Test public void testOnlyModelClass() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ public model class B{}

                """,
                "/A.java:2: error: class B is public, should be declared in a file named B.java", 19);
    }

    @Test public void testOnlyModelClass1() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ class B{}

                """,
                "/A.java:2: error: A method or type declaration within a JML annotation must be model: B", 6);
    }

    @Test public void testOnlyModelClass2() {
        helpTCText("A.java",
                """
                public class A {}
                 public /*@ model*/ class B{}
                """
                ,"/A.java:2: error: class B is public, should be declared in a file named B.java", 21
                ,"/A.java:2: error: A Java declaration (not within a JML annotation) may not be either ghost or model: B", 13
                );
    }

    @Test public void testOnlyModelClass3() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ model class B{}

                """
                );
    }

    // Tests 4, 4a, 4b check that JML comments at the very end of a file
    // are indeed processed.  There had been a bug in the OpenJDK scanner that
    // ignored comments at the end of a file.
    @Test public void testOnlyModelClass4() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ public model class B{}
                """,
                "/A.java:2: error: class B is public, should be declared in a file named B.java", 19);
    }

    @Test public void testOnlyModelClass4a() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ public model class B{}
                """,
                "/A.java:2: error: class B is public, should be declared in a file named B.java", 19);
    }

    @Test public void testOnlyModelClass4b() {
        helpTCText("A.java",
                """
                public class A {}
                 /*@ public model class B{}*/
                """,
                "/A.java:2: error: class B is public, should be declared in a file named B.java", 19);
    }

    @Test public void testOnlyModelClass6() {
        helpTCText("A.java",
                """
                public class A {}
                 @Model class B{}

                """
                ,"/A.java:2: error: cannot find symbol\n  symbol: class Model",3
                );
    }

    @Test public void testOnlyModelClass7() {
        helpTCText("A.java",
                """
                public class A {}
                 //@ @Model class B{}

                """
                ,"/A.java:2: error: cannot find symbol\n  symbol: class Model",7
                ,"/A.java:2: error: A method or type declaration within a JML annotation must be model: B", 13
                );
    }

    @Test public void testOnlyModelClass6a() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                public class A {}
                 @Model class B{}

                """
                ,"/A.java:3: error: A Java declaration (not within a JML annotation) may not be either ghost or model: B", 2
                );
    }
   @Test public void testOnlyModelClass7a() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                public class A {}
                 //@ @Model class B{}

                """
                );
    }

    @Test public void testCUMods() {
        helpTCText("t/A.java",
                """
                @Pure package t; import org.jmlspecs.annotation.*;
                 public /*@ pure */ @Pure class A{}
                """
                ,"/t/A.java:1: error: package annotations should be in file package-info.java",1
                ,"/t/A.java:2: error: modifier pure may not be repeated", 21
                ,"/t/A.java:2: error: Associated declaration: /t/A.java:2:", 13
                );
    }

    @Test public void testCUMods2() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public /*@ pure */ @Pure class A{}
                """
                ,"/t/A.java:2: error: modifier pure may not be repeated", 21
                ,"/t/A.java:2: error: Associated declaration: /t/A.java:2:", 13
                );
    }

    @Test public void testCUMods3() {
        helpTCText("t/A.java",
                """
                package t; /*@ pure */ import org.jmlspecs.annotation.*;
                 public /*@ pure */ class A{}
                """
                ,"/t/A.java:1: error: No modifiers are allowed on an import statement", 16
                );
    }

    @Test public void testCUMods4() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public /*@ pure */ @Pure class A{}
                """
                ,"/t/A.java:2: error: modifier pure may not be repeated", 21
                ,"/t/A.java:2: error: Associated declaration: /t/A.java:2:", 13
                );
    }

    @Test public void testCUMods5() {
        helpTCText("t/A.java",
                """
                package t; @Pure import org.jmlspecs.annotation.*;
                 public @Pure class A{}
                """
                ,"/t/A.java:1: error: class, interface, enum, or record expected", 18
                );
    }

    @Test public void testInterface1() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ instance model  int i; */ } public class A implements I { /*@ represents i = 8; */ }
                """
                );  // OK no errors
    }

    @Test public void testInterface1a() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@  model static int i; */ } public class A implements I { /*@ represents i = 8; */ }
                """
                ,"/t/A.java:2: error: A represents clause and its associated model field must both be static or both not be static",80
                ,"/t/A.java:2: error: A represents clause must be declared in the same class as the static model field it represents: t.I.i",91
                ,"/t/A.java:2: Note: Associated declaration: /t/A.java:2:",38
                );
    }

    @Test public void testInterface1b() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ model instance int i; */ } public class A implements I { /*@ static represents i = 8; */ }
                """
                ,"/t/A.java:2: error: A represents clause and its associated model field must both be static or both not be static",88
                );
    }

    @Test public void testInterface1c() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ model static int i; */ } public class A implements I { /*@ static represents i = 8; */ }
                """
                ,"/t/A.java:2: error: A represents clause must be declared in the same class as the static model field it represents: t.I.i",97
                ,"/t/A.java:2: Note: Associated declaration: /t/A.java:2:",37
                );
    }

    // make sure ghost fields are not final by default; should be static by default
    @Test public void testInterface2() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ ghost int i; */ } public class A implements I { static void m() { /*@ set i = 8; */ }}
                """
                ); // OK - no errors
    }

    // make sure that instance works
    @Test public void testInterface3() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ instance ghost int i; */ } public class A implements I { static void m() { /*@ set i = 8; */ }}
                """
                ,"/t/A.java:2: error: non-static variable i cannot be referenced from a static context",103
                );
    }

    // cannot be model and final // FIXME - it should be allowed I think?
    @Test public void testInterface4() {
        helpTCText("t/A.java",
                """
                package t;
                 interface I { /*@ final model static int i; */ } public class A implements I { /*@ final model instance int j = 0;*/ }
                """
//                ,"/t/A.java:2: error: A declaration may not be both model and final",26
//                ,"/t/A.java:2: error: A declaration may not be both model and final",84
                );
    }

    @Test public void testMatchClass() {
        addMockFile("$A/A.jml"," class A {}");
        helpTCText("A.java","public class A{}"
                ,"/$A/A.jml:1: error: The type A in the specification matches a Java type with different modifiers: public", 2
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:", 8
                );
    }

    @Test public void testMatchClass2() {
        addMockFile("$A/A.jml","public class A<T> {}");
        helpTCText("A.java","public class A<T,U>{}"
                ,"/$A/A.jml:1: error: The type A<T> in the specification matches a Java type A<T,U> with a different number of type arguments", 8
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:", 8
                );
    }

    @Test public void testMatchClass3() { // FIXME - this should fail - need to compare the type parameters
        addMockFile("$A/A.jml","public class A<T> {}");
        helpTCText("A.java","public class A<T extends java.util.List>{}");//,
               // "/A.java:1: error: The type A in the specification matches a Java type A with different modifiers: public ", 2);
    }

    @Test public void testMatchField() {
        addMockFile("$A/A.jml","public class A { int k; }");
        helpTCText("A.java","public class A{}",
                "/$A/A.jml:1: error: There is no field to match this Java declaration in the specification file: A.k", 22);
    }

    @Test public void testMatchField2() {
        addMockFile("$A/A.jml","public class A { /*@ ghost int k; */}");
        helpTCText("A.java","public class A{}");  // OK
    }

    @Test public void testMatchField2a() {
        addMockFile("$A/A.jml","public class A { /*@ model int k; */}");
        helpTCText("A.java","public class A{}");  // OK
    }

    @Test public void testMatchField3() {
        addMockFile("$A/A.jml","public class A { /*@ ghost int k; */}");
        helpTCText("A.java","public class A{}");  // OK
    }

    /** Missing a ghost or model modifier */
    @Test public void testMatchField3a() {
        addMockFile("$A/A.jml","public class A { /*@ int k; */}");
        helpTCText("A.java","public class A{}"
                ,"/$A/A.jml:1: error: A declaration within a JML annotation must be either ghost or model: A.k", 26
                );
    }

    // A .jml initializer is permitted; it is compared with the value at the end of initialization by ESC and RAC (#774)
    @Test public void testMatchField4() {
        addMockFile("$A/A.jml","public class A { int k=0; }");
        helpTCText("A.java","public class A{ int k; }");
    }

    @Test public void testMatchField5() {
        addMockFile("$A/A.jml","public class A { public int k; }");
        helpTCText("A.java","public class A{ protected int k; }"
                ,"/$A/A.jml:1: error: The field A.k in the specification matches a Java field with different modifiers: public protected", 29
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:", 31
                );
    }

    @Test public void testMatchField6() {
        addMockFile("$A/A.jml","public class A { boolean k; }");
        helpTCText("A.java","public class A{ int k; }"
                ,"/$A/A.jml:1: error: Type of field A.k in specification differs from type in source/binary: boolean vs. int",18
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",21
                );
    }

    @Test public void testMatchField7() {
        addMockFile("$A/A.jml","public class A { String k; }");
        helpTCText("A.java","public class A{ Object k; }",
                "/$A/A.jml:1: error: Type of field A.k in specification differs from type in source/binary: java.lang.String vs. java.lang.Object",18
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",24
        		);
    }

    @Test public void testMatchField8() {
        addMockFile("$A/A.jml","public class A { Object k; }");
        helpTCText("A.java","public class A{ java.lang.Object k; }"); // OK
    }

    @Test public void testMatchField9() {
        addMockFile("$A/A.jml","public class A { Class<String> k; }");
        helpTCText("A.java","public class A{ Class<Object> k; }",
                "/$A/A.jml:1: error: Type of field A.k in specification differs from type in source/binary: java.lang.Class<java.lang.String> vs. java.lang.Class<java.lang.Object>", 23
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",31
        		);
    }

    @Test public void testMatchMethod() {
        addMockFile("$A/A.jml","public class A { void m(int i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {} void m(int i) {} }");
    }

    @Test public void testMatchMethod1() {
        addMockFile("$A/A.jml","public class A { void m(int i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {} void m(Object i) {} }",
                "/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.m(int)", 23
                );
    }

    @Test public void testMatchMethod2() { // Should be OK
        addMockFile("$A/A.jml","public class A { void m(Object i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {} void m(java.lang.Object i) {} }");
    }

    @Test public void testMatchMethod3() {
        addMockFile("$A/A.jml","public class A { void m(int i, boolean j); }");
        helpTCText("A.java","public class A{ void m(boolean i) {} void m(int i) {} }"
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.m(int,boolean)", 23
                );
    }

    @Test public void testMatchMethod4() {
        addMockFile("$A/A.jml","public class A { public void m(int i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {} void m(int i) { } }"
                ,"/$A/A.jml:1: error: The method A.m(int) in the specification matches a Java method with different modifiers: public", 30
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",43);
    }

    @Test public void testMatchMethod5() {
        addMockFile("$A/A.jml","public class A { public Object m(int i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {}  private java.lang.Object m(int i) { return null; } }"
                ,"/$A/A.jml:1: error: The method A.m(int) in the specification matches a Java method with different modifiers: public private", 32
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",64
                );
    }

    @Test public void testMatchMethod6() {
        addMockFile("$A/A.jml","public class A { public void m(int i); }");
        helpTCText("A.java","public class A{ void m(boolean i) {}  public String m(int i) { return null; } }"
                ,"/$A/A.jml:1: error: The result type of method A.m(int) in the specification differs from the type in the source/binary: void vs. java.lang.String", 25
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:", 53
                );
    }

    @Test public void testMatchMethod6a() {
        addMockFile("$A/A.jml","public class A { public void m(int i); }");
        helpTCText("A.java","public class A{ public void m(int i) {}  public String m(int i) { return null; } }"
        		,"/A.java:1: error: method m(int) is already defined in class A", 56
                );
    }

    @Test public void testMatchMethod6b() {
        addMockFile("$A/A.jml","public class A { public void m(boolean i); }");
        helpTCText("A.java","public class A{ public void m(boolean i) {}  public void m(int i) { } }"
                );
    }

    @Test public void testMatchMethod7() {
        addMockFile("$A/A.jml","public class A { public void m(int j, Object k); }");
        helpTCText("A.java","public class A{ void m(boolean i) {}  public String m(int i, Object mm) { return null; } }"
                ,"/$A/A.jml:1: error: The result type of method A.m(int,java.lang.Object) in the specification differs from the type in the source/binary: void vs. java.lang.String",25
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:", 53
                );
    }

    @Test public void testMatchMethod8() {
        addMockFile("$A/A.jml","public class A { public void m() {} }");
        helpTCText("A.java","public class A{ void m(boolean i) {}  public void m() {  } }",
                "/$A/A.jml:1: error: The specification of the method A.m() must not have a body",34);
    }

    @Test public void testTopLevelClass() {
        helpTCText("A.java","/*@pure nullable_by_default*/ public class A{ }"
        );
    }

    @Test public void testTopLevelClass2() {
        helpTCText("A.java","/*@helper ghost spec_public*/ public class A{ }"
                ,"/A.java:1: error: This JML modifier is not allowed for a type declaration",4
                ,"/A.java:1: error: This JML modifier is not allowed for a type declaration",11
                ,"/A.java:1: warning: [jml-lint] There is no point to a declaration being both public and spec_public",17
        );
    }

    @Test public void testTopLevelClass3() {
        helpTCText("A.java","/*@ model */ public class A{ }"
                ,"/A.java:1: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A",5
        );
    }

    // skipesc and skiprac are allowed on every class and on every method except that skiprac is not allowed on model
    // methods and nested model classes, which exist only for RAC
    @Test public void testSkip() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                /*@ skipesc skiprac */ public class A {
                    /*@ skipesc skiprac */ static class N {}
                    @SkipEsc @SkipRac interface I {
                        /*@ skipesc skiprac */ default void d() {}
                        /*@ skipesc skiprac */ void a();
                    }
                    /*@ skipesc skiprac */ enum E { A }
                    /*@ skipesc skiprac */ record R(int i) {}
                    /*@ skipesc skiprac */ A() {}
                    @SkipEsc @SkipRac void m() { /*@ skipesc skiprac */ class L {} }
                    //@ skipesc model void mm() {}
                    //@ skipesc model static class M {}
                }
                @SkipEsc @SkipRac interface J {}
                """
        );
    }

    @Test public void testSkip2() {
        helpTCText("A.java",
                """
                public class A {
                    //@ skiprac model void mm() {}
                    //@ skiprac model static class M {}
                    /*@ skipesc */ int f;
                    /*@ skiprac */ int g;
                }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a model method declaration",9
                ,"/A.java:3: error: This JML modifier is not allowed for a nested model type declaration",9
                ,"/A.java:4: error: This JML modifier is not allowed for a field declaration",9
                ,"/A.java:5: error: This JML modifier is not allowed for a field declaration",9
        );
    }

    @Test public void testTopLevelInterface() {
        helpTCText("A.java","/*@pure nullable_by_default*/ public interface A{ }"
        );
    }

    @Test public void testTopLevelInterface2() {
        helpTCText("A.java","/*@helper ghost spec_protected*/ public interface A{ }"
                ,"/A.java:1: error: This JML modifier is not allowed for a type declaration",4
                ,"/A.java:1: error: This JML modifier is not allowed for a type declaration",11
                ,"/A.java:1: warning: [jml-lint] There is no point to a declaration being both public and spec_protected",17
        );
    }

    @Test public void testTopLevelInterface3() {
        helpTCText("A.java","/*@ model*/ public interface A{ }"
                ,"/A.java:1: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A",5
        );
    }

    @Test public void testNestedClass() {
        helpTCText("A.java","public class A{ /*@pure spec_public*/ private class B {}}"
        );
    }

    @Test public void testNestedClass2() {
        helpTCText("A.java","public class A{ /*@pure spec_protected*/ private class B {}}"
        );
    }

    @Test public void testNestedClass3() {
        helpTCText("A.java","public class A{ /*@helper ghost */ public class B {}}"
                ,"/A.java:1: error: This JML modifier is not allowed for a nested type declaration",20
                ,"/A.java:1: error: This JML modifier is not allowed for a nested type declaration",27
        );
    }

    // TODO - It seems this should be allowed, but check the JML definition
    @Test public void testNestedClass3a() {
        helpTCText("A.java","public class A{ /*@nullable_by_default*/ public class B {}}"
        );
    }

    @Test public void testNestedClass4() {
        helpTCText("A.java","public class A{ /*@spec_public spec_protected*/ private class B {}}"
                ,"/A.java:1: error: A declaration may not be both spec_public and spec_protected",20
                ,"/A.java:1: error: Associated declaration: /A.java:1:",32
        );
    }

    @Test public void testNestedClass5() {
        helpTCText("A.java","public class A{ /*@ model*/ private class B {}}"
                ,"/A.java:1: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A.B",21
        );
    }

    @Test public void testNestedInterface() {
        helpTCText("A.java","public class A{ /*@pure spec_public*/ private interface B {}}"
        );
    }

    @Test public void testNestedInterface2() {
        helpTCText("A.java","public class A{ /*@pure spec_protected*/ private interface B {}}"
        );
    }

    @Test public void testNestedInterface3() {
        helpTCText("A.java","public class A{ /*@helper ghost */ public interface B {}}"
                ,"/A.java:1: error: This JML modifier is not allowed for a nested type declaration",20
                ,"/A.java:1: error: This JML modifier is not allowed for a nested type declaration",27
        );
    }

    @Test public void testNestedInterface4() {
        helpTCText("A.java","public class A{ /*@ model */ public interface B {}}"
        		,"/A.java:1: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A.B",21
        );
    }

    // TODO - It seems this should be allowed, but check the JML definition
    @Test public void testNestedInterface5() {
        helpTCText("A.java","public class A{ /*@nullable_by_default*/ public interface B {}}"
        );
    }

    @Test public void testNestedInterface6() {
        helpTCText("A.java","public class A{ /*@spec_public spec_protected*/ private interface B {}}"
                ,"/A.java:1: error: A declaration may not be both spec_public and spec_protected",20
                ,"/A.java:1: error: Associated declaration: /A.java:1:",32
                );
    }

    @Test public void testLocalClass() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@ pure  */ class C {}; } }
                """
                );

    }

    @Test public void testLocalClass1() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@ model  */ class C {}; } }
                """
                ,"/A.java:2: error: A Java declaration (not within a JML annotation) may not be either ghost or model: C",6
                );

    }

    @Test public void testLocalClass2() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@ model   class C {}*/ } }
                """
                );

    }

    @Test public void testLocalClass2a() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@         class C {};*/ } }
                """
        		,"/A.java:2: error: A method or type declaration within a JML annotation must be model: C", 14
                );

    }

    @Test public void testLocalClass3() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@ helper spec_public */ class C {}; } }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a local type declaration",6
                ,"/A.java:2: error: This JML modifier is not allowed for a local type declaration",13
                );

    }

    @Test public void testLocalClass4() {
        helpTCText("A.java",
                """
                public class A{ void m() {
                 /*@ ghost  class C {} */ } }
                """
                ,"/A.java:2: error: A method or type declaration within a JML annotation must be model: C",13
                ,"/A.java:2: error: This JML modifier is not allowed for a local type declaration",6
                );

    }

    @Test public void testField() {
        helpTCText("A.java","public class A{ /*@spec_public spec_protected*/ Object o;}"
                ,"/A.java:1: error: A declaration may not be both spec_public and spec_protected",20
                ,"/A.java:1: error: Associated declaration: /A.java:1:",32
                );
    }

    @Test public void testField1() {
        helpTCText("A.java","public class A{ /*@non_null nullable*/ Object o;}"
                ,"/A.java:1: error: Entity has conflicting nullity annotations",20
                ,"/A.java:1: error: Associated declaration: /A.java:1:",29
                );
    }

    @Test public void testField2() {
        helpTCText("A.java","public class A{ /*@spec_public instance monitored non_null*/ Object o;}"
                );
    }

    @Test public void testField3() {
        helpTCText("A.java","public class A{ /*@spec_protected instance monitored nullable*/ Object o;}"
                );
    }

    @Test public void testField4() {
        helpTCText("A.java","public class A{ /*@helper*/ Object o;}"
                ,"/A.java:1: error: This JML modifier is not allowed for a field declaration",20
                );
    }

    @Test public void testGhostField() {
        helpTCText("A.java","public class A{ /*@ghost Object o; */}"
                );
    }

    @Test public void testGhostField1() {
        helpTCText("A.java","public class A{ /*@ghost non_null nullable Object o; */}"
                ,"/A.java:1: error: Entity has conflicting nullity annotations",26
                ,"/A.java:1: error: Associated declaration: /A.java:1:",35
                );
    }

    @Test public void testGhostField2() {
        helpTCText("A.java","public class A{ /*@ghost instance monitored non_null Object o; */}"
                );
    }

    @Test public void testGhostField3() {
        helpTCText("A.java","public class A{ /*@ghost instance monitored nullable Object o; */}"
                );
    }

    @Test public void testGhostField4() {
        helpTCText("A.java","public class A{ /*@ghost helper spec_protected Object o;*/}" // FIXME - name modifier and need messages for both
                ,"/A.java:1: error: This JML modifier is not allowed for a ghost field declaration",26
                ,"/A.java:1: error: This JML modifier is not allowed for a ghost field declaration",33
                );
    }

    @Test public void testGhostField5() {
        helpTCText("A.java","public class A{ /*@ghost helper spec_public Object o;*/}" // FIXME - name modifier and need messages for both
                ,"/A.java:1: error: This JML modifier is not allowed for a ghost field declaration",26
                ,"/A.java:1: error: This JML modifier is not allowed for a ghost field declaration",33
                );
    }


    @Test public void testModelField() {
        helpTCText("A.java","public class A{ /*@model ghost Object oooo; */}"
                ,"/A.java:1: error: This JML modifier is not allowed for a ghost field declaration",20
                );
    }

    @Test public void testModelField1() {
        helpTCText("A.java","public class A{ /*@model non_null nullable Object o; */}"
                ,"/A.java:1: error: Entity has conflicting nullity annotations",26
                ,"/A.java:1: error: Associated declaration: /A.java:1:",35
                );
    }

    @Test public void testModelField2() {
        helpTCText("A.java","public class A{ /*@model instance non_null Object o; */}"
                );
    }

    @Test public void testModelField3() {
        helpTCText("A.java","public class A{ /*@model instance nullable Object o; */}"
                );
    }

    @Test public void testModelField4() {
        helpTCText("A.java","public class A{ /*@model helper monitored spec_public Object o;*/}"
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",26
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",33
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",43
                );
    }

    @Test public void testModelField5() {
        helpTCText("A.java","public class A{ /*@model helper monitored spec_protected Object o;*/}"
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",26
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",33
                ,"/A.java:1: error: This JML modifier is not allowed for a model field declaration",43
                );
    }

    @Test public void testMethod() {
        helpTCText("A.java","public class A{ /*@ pure spec_protected extract non_null */ Object m(){ return null; } }"
                );
    }

    @Test public void testMethod0() {
        helpTCText("A.java","public class A{ /*@ pure helper private extract non_null */ Object m(){ return null; } }"
                );
    }

    @Test public void testInterfaceMethod() {
        helpTCText("A.java","public interface A{ /*@ pure spec_protected extract non_null */ Object m(); }"
                ,"/A.java:1: error: This JML modifier is not allowed for a interface method declaration",45
                );
    }

    @Test public void testMethod2() {
        helpTCText("A.java","public class A{ /*@ pure spec_public nullable */ Object m(){ return null;} }"
                );
    }

    @Test public void testMethod2a() {
        helpTCText("A.java","public class A{ /*@ pure helper private nullable */ Object m(){ return null;} }"
                );
    }

    @Test public void testMethod3() {
        helpTCText("A.java","public class A{ /*@ query */ void m(){} }"
                );
    }

    @Test public void testMethod4() {
        helpTCText("A.java","public class A{ /*@ spec_public spec_protected */ void m(){} }"
                ,"/A.java:1: error: A declaration may not be both spec_public and spec_protected",21
                ,"/A.java:1: error: Associated declaration: /A.java:1:",33
                );
    }

    @Test public void testMethod5() {
        helpTCText("A.java","public class A{ /*@ non_null nullable */ Object m(){return null;} }"
                ,"/A.java:1: error: Entity has conflicting nullity annotations",21// FIXME - duplicate
                ,"/A.java:1: error: Associated declaration: /A.java:1:",30
                ,"/A.java:1: error: A declaration may not be both non_null and nullable",21
                ,"/A.java:1: error: Associated declaration: /A.java:1:",30
                );
    }

    @Test public void testConstructor() {
        helpTCText("A.java","public class A{ /*@ pure spec_protected extract */ A(){} }"
                );
    }

    @Test public void testConstructor0() {
        helpTCText("A.java","public class A{ /*@ pure extract helper private */ A(){} }"
                );
    }

    @Test public void testConstructor1() {
        helpTCText("A.java","public class A{ /*@ pure spec_public */ A(){} }"
                );
    }

    @Test public void testConstructor1a() {
        helpTCText("A.java","public class A{ /*@ pure helper private */ A(){} }"
                );
    }

    @Test public void testConstructor3() {
        helpTCText("A.java",
                """
                public class A{
                /*@ instance non_null nullable */ A(){} }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",5
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",14
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",23
                );
    }

    @Test public void testConstructor4() {
        helpTCText("A.java",
                """
                public class A{
                /*@ spec_public spec_protected */ A(){} }
                """
                ,"/A.java:2: error: A declaration may not be both spec_public and spec_protected",5
                ,"/A.java:2: error: Associated declaration: /A.java:2:",17
                );
    }

    @Test public void testConstructor5() {
        helpTCText("A.java",
                """
                public class A{
                /*@ spec_pure */ A(){} }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",5
                );
    }

    @Test public void testConstructor6() {
        helpTCText("A.java",
                """
                public class A{
                /*@ strictly_pure */ A(){} }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",5
                ,"/A.java:2: error: strictly_pure methods may not call pure methods: Object()", 25
                ,"/A.java:2: error: Associated declaration: /A.java:2:", 5
                );
    }

    @Test public void testConstructor7() {
        helpTCText("A.java",
                """
                public class A{
                /*@ no_state */ A(){} }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a constructor declaration",5
                ,"/A.java:2: error: no_state methods may not call pure methods: Object()", 20
                ,"/A.java:2: error: Associated declaration: /A.java:2:", 5
                );
    }


    @Test public void testModelMethod() {
        helpTCText("A.java","public class A{ /*@ model pure extract non_null Object m(){ return null; } */ }"
                );
    }

    @Test public void testModelMethod0() {
        helpTCText("A.java","public class A{ /*@ model pure extract private helper non_null Object m(){ return null; } */ }"
                );
    }

    @Test public void testInterfaceModelMethod() {
        helpTCText("A.java","public interface A{ /*@ model pure extract non_null Object m(); */ }"
                ,"/A.java:1: error: This JML modifier is not allowed for a interface model method declaration",36
                );
    }

    @Test public void testModelMethod1() {
        helpTCText("A.java","public class A{ /*@ model pure nullable Object m(){ return null; } */ }"
                );
    }

    @Test public void testModelMethod1a() {
        helpTCText("A.java","public class A{ /*@ model pure private helper nullable Object m(); */ }"
                );
    }

    @Test public void testModelMethod2() {
        helpTCText("A.java","public class A{ /*@ model instance spec_public spec_protected void m(){}*/  }"
                ,"/A.java:1: error: This JML modifier is not allowed for a model method declaration",27
                ,"/A.java:1: error: This JML modifier is not allowed for a model method declaration",36
                ,"/A.java:1: error: This JML modifier is not allowed for a model method declaration",48
                );
    }

    @Test public void testModelMethod3() {
        helpTCText("A.java","public class A{ /*@ model non_null nullable  Object m(){ return null; }*/ }"
                ,"/A.java:1: error: Entity has conflicting nullity annotations",27// FIXME - duplicate
                ,"/A.java:1: error: Associated declaration: /A.java:1:",36
                ,"/A.java:1: error: A declaration may not be both non_null and nullable",27
                ,"/A.java:1: error: Associated declaration: /A.java:1:",36
                );
    }

    @Test public void testModelMethod4() {  //
        helpTCText("A.java","public class A{ /*@ model non_null */  Object m(){ return null;} }"
                ,"/A.java:1: error: A Java method declaration must not be marked model: A.m()",21
                );
    }


    @Test public void testModelConstructor() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                /*@ model pure extract  A(){} */ }
                """
                );
    }

    @Test public void testModelConstructor0() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                /*@ model pure private helper extract  A(){} */ }
                """
                );
    }

    @Test public void testModelConstructor1() {
        helpTCText("A.java","public class A{ /*@ model pure  */ A(){} }"
                ,"/A.java:1: error: A Java method declaration must not be marked model: A.A()",21
                );
    }

    @Test public void testModelConstructor1a() {
        helpTCText("A.java","public class A{ /*@  pure private helper */ A(){} }"
                );
    }


    @Test public void testModelConstructor2() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                /*@ model instance spec_public spec_protected A(){} */ }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a model constructor declaration",11
                ,"/A.java:2: error: This JML modifier is not allowed for a model constructor declaration",20
                ,"/A.java:2: error: This JML modifier is not allowed for a model constructor declaration",32
                );
    }

    @Test public void testModelConstructor2a() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                /*@ model non_null nullable A(){} */ }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a model constructor declaration",11
                ,"/A.java:2: error: This JML modifier is not allowed for a model constructor declaration",20
                );
    }

    @Test public void testFormal() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m(
                    /*@ non_null */ Object o,
                    /*@ nullable */ Object oo,
                    /*@ ghost non_null nullable */ Object ooo,
                    /*@ non_null non_null */ Object ooob,
                    /*@ spec_public */ Object oooo
                   ) {}
                }
                """
                ,"/A.java:5: error: Entity has conflicting nullity annotations",15
                ,"/A.java:5: error: Associated declaration: /A.java:5:",24
                ,"/A.java:6: error: org.jmlspecs.annotation.NonNull is not a repeatable annotation interface", 18
                ,"/A.java:5: error: This JML modifier is not allowed for a formal parameter",9
                ,"/A.java:7: error: This JML modifier is not allowed for a formal parameter",9
                );
    }

    @Test public void testLocalVar() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ uninitialized non_null */ Object o;} }
                """
                );
    }

    @Test public void testLocalVar1() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ uninitialized nullable */ Object o;} }
                """
                );
    }

    @Test public void testLocalVar2() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ ghost non_null */ Object o;} }
                """
                ,"/A.java:3: error: A Java local variable declaration (not within a JML annotation) may not be ghost: o in A.m()",31
                );
    }

    @Test public void testLocalVar3() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ ghost non_null Object o; */} }
                """
                );
    }

    @Test public void testLocalVar4() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ non_null non_null Object o; */} }
                """
                ,"/A.java:3: error: org.jmlspecs.annotation.NonNull is not a repeatable annotation interface",15
                ,"/A.java:3: error: A local declaration within a JML annotation must be ghost: o in A.m()",31
                );
    }

    @Test public void testLocalVar5() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ non_null nullable */ Object o; } }
                """
                ,"/A.java:3: error: Entity has conflicting nullity annotations",6
                ,"/A.java:3: error: Associated declaration: /A.java:3:",15
                );
    }

    @Test public void testLocalVar6() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ helper */ Object o; } }
                """
                ,"/A.java:3: error: This JML modifier is not allowed for a local variable declaration",6
                );
    }

    @Test public void testLocalVar7() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@ helper ghost  Object o; */} }
                """
                ,"/A.java:3: error: This JML modifier is not allowed for a local variable declaration",6
                );
    }

    @Test public void testLocalVar8() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  void m() {
                 /*@   Object o; */} }
                """
                ,"/A.java:3: error: A local declaration within a JML annotation must be ghost: o in A.m()",15
                );
    }

    @Test public void testSpec() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ public requires true;
                  void m() {} }
                """
                ,"/A.java:2: error: No modifiers are allowed prior to a lightweight specification case",7
                );
    }

    @Test public void testSpec2() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ pure requires true;
                  void m() {} }
                """
                ,"/A.java:2: error: No modifiers are allowed prior to a lightweight specification case",7
                );
    }

    @Test public void testSpec3() {
        expectedExit = 0;
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ code requires true;
                  void m() {} }
                """
                ,"/A.java:2: warning: This code token is misplaced - it must be just prior to a behavior or example token",7
                );
    }

    @Test public void testSpec4() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ public behavior
                  //@   requires true;
                  public void m() {} }
                """
                ); // OK
    }

    @Test public void testSpec5() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ pure behavior
                  //@   requires true;
                  public void m() {} }
                """
                ,"/A.java:2: error: This JML modifier is not allowed for a specification case",7
                );
    }

    @Test public void testSpec6() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ private code behavior requires true;
                  void m() {} }
                """
                ); // OK
    }

    // A spec case of an abstract method may not be a code case (#1410)
    @Test public void gitbug1410() {
        helpTCText("A.java",
                """
                public abstract class A {
                  //@ public code normal_behavior
                  //@   ensures true;
                  public abstract int m();
                  //@ public normal_behavior
                  //@   ensures true;
                  //@ also public code behavior
                  //@   ensures true;
                  public abstract int mm();
                  interface I {
                    //@ public code exceptional_behavior
                    //@   signals_only RuntimeException;
                    int i();
                  }
                }
                """
                ,"/A.java:2: error: A specification case of an abstract method may not be labeled as 'code': A.m()",19
                ,"/A.java:7: error: A specification case of an abstract method may not be labeled as 'code': A.mm()",24
                ,"/A.java:11: error: A specification case of an abstract method may not be labeled as 'code': A.I.i()",21
                );
    }

    // Code cases are allowed on methods that are not abstract, even if no body is given (#1410)
    @Test public void gitbug1410_ok() {
        helpTCText("A.java",
                """
                public abstract class A {
                  //@ public code normal_behavior
                  //@   ensures true;
                  public A() {}
                  //@ public code normal_behavior
                  //@   ensures true;
                  public int m() { return 1; }
                  //@ public code normal_behavior
                  //@   ensures true;
                  public native int n();
                  //@ public code normal_behavior
                  //@   ensures true;
                  //@ model pure public int mm();
                  interface I {
                    //@ public code normal_behavior
                    //@   ensures true;
                    default int d() { return 1; }
                    //@ public code normal_behavior
                    //@   ensures true;
                    static int s() { return 1; }
                    //@ public code normal_behavior
                    //@   ensures true;
                    //@ model pure public int im();
                  }
                }
                """
                );
    }

    // The same for a .jml file, where no method has a body (#1410)
    @Test public void gitbug1410_jml() {
        addMockFile("$A/A.jml",
                """
                public abstract class A {
                  //@ public code normal_behavior
                  //@   ensures true;
                  public abstract int m();
                  //@ public code normal_behavior
                  //@   ensures true;
                  public int c();
                  interface I {
                    //@ public code normal_behavior
                    //@   ensures true;
                    int i();
                    //@ public code normal_behavior
                    //@   ensures true;
                    default int d();
                  }
                }
                """);
        helpTCText("A.java",
                """
                public abstract class A {
                  public abstract int m();
                  public int c() { return 1; }
                  interface I {
                    int i();
                    default int d() { return 1; }
                  }
                }
                """
                ,"/$A/A.jml:2: error: A specification case of an abstract method may not be labeled as 'code': A.m()",19
                ,"/$A/A.jml:9: error: A specification case of an abstract method may not be labeled as 'code': A.I.i()",21
                );
    }

    // The same for the .jml file of a binary class (#1410)
    @Test public void gitbug1410_binary() {
        addMockFile("$A/java/io/Flushable.jml",
                """
                package java.io;
                public interface Flushable {
                  //@ public code behavior
                  //@   ensures true;
                  void flush() throws IOException;
                }
                """);
        addMockFile("$A/java/util/function/LongPredicate.jml",
                """
                package java.util.function;
                public interface LongPredicate {
                  //@ public code behavior
                  //@   ensures true;
                  default LongPredicate negate();
                }
                """);
        helpTCText("A.java",
                """
                public class A {
                  void m(java.io.Flushable f, java.util.function.LongPredicate p) throws java.io.IOException { f.flush(); p.negate(); }
                }
                """
                ,"/$A/java/io/Flushable.jml:3: error: A specification case of an abstract method may not be labeled as 'code': java.io.Flushable.flush()",19
                );
    }

    // A model method may not throw, so nothing in its specification may say that it does (#1390)
    @Test public void gitbug1390() {
        helpTCText("A.java",
                """
                public class A {
                  //@ public exceptional_behavior
                  //@   requires i == 0;
                  //@ model public pure static int exc(int i);
                  //@ signals (Exception) false;
                  //@ model public pure static int sig(int i);
                  //@ signals_only \\nothing;
                  //@ model public pure static int sigonly(int i);
                  //@ requires i > 0 else IllegalArgumentException;
                  //@ model public pure static int reqElse(int i);
                  //@ recommends i > 0 else IllegalArgumentException;
                  //@ model public pure static int recElse(int i);
                  //@ model public pure static int thr(int i) throws Exception;
                  //@ public behavior
                  //@   requires i > 0;
                  //@   {| signals (RuntimeException) true; also ensures true; |}
                  //@ model public pure static int nested(int i);
                  //@ requires i > 0;
                  //@ implies_that
                  //@   signals_only RuntimeException;
                  //@ model public pure static int implies(int i);
                  //@ signals_only RuntimeException;
                  //@ model public A(int i);
                  /*@ model public static class M {
                        signals_only RuntimeException;
                        public pure int m(int i);
                      } */
                }
                """
                ,"/A.java:2: error: The exceptional_behavior specification case is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.exc(int)",14
                ,"/A.java:5: error: The signals clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.sig(int)",7
                ,"/A.java:7: error: The signals_only clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.sigonly(int)",7
                ,"/A.java:9: error: The requires clause with an else exception is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.reqElse(int)",27
                ,"/A.java:11: error: The recommends clause with an else exception is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.recElse(int)",29
                ,"/A.java:13: error: The throws clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.thr(int)",54
                ,"/A.java:16: error: The signals clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.nested(int)",12
                ,"/A.java:20: error: The signals_only clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.implies(int)",9
                ,"/A.java:22: error: The signals_only clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.A(int)",7
                ,"/A.java:25: error: The signals_only clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: A.M.m(int)",9
                );
    }

    // Allowed: specifications of model methods that say nothing about exceptions, and any clauses on Java methods (#1390)
    @Test public void gitbug1390_ok() {
        helpTCText("A.java",
                """
                public class A {
                  //@ requires i > 0;
                  //@ ensures \\result > 0;
                  //@ model public pure static int light(int i);
                  //@ public behavior
                  //@   requires i > 0;
                  //@ also public normal_behavior
                  //@   requires i < 0;
                  //@ model public pure static int heavy(int i);
                  //@ requires i > 0 else IllegalArgumentException;
                  //@ signals_only Exception;
                  /*@ pure */ public static int java(int i) throws Exception { return i; }
                  //@ public exceptional_behavior
                  //@   requires i == 0;
                  //@   signals (RuntimeException) true;
                  //@ pure
                  public static int java2(int i) { return 10/i; }
                }
                """
                );
    }

    // The same for the .jml file of a binary class (#1390)
    @Test public void gitbug1390_binary() {
        addMockFile("$A/java/util/function/LongPredicate.jml",
                """
                package java.util.function;
                public interface LongPredicate {
                  //@ signals (Exception) false;
                  //@ model pure public static int mm();
                  //@ public behavior
                  //@   signals (Exception) false;
                  default LongPredicate negate();
                }
                """);
        helpTCText("A.java",
                """
                public class A {
                  void m(java.util.function.LongPredicate p) { p.negate(); }
                }
                """
                ,"/$A/java/util/function/LongPredicate.jml:3: error: The signals clause is not allowed here, since model methods and methods of JML primitive types never throw exceptions: java.util.function.LongPredicate.mm()",7
                );
    }

    @Test public void testSpec7() {
    	expectedExit = 0;
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ public also behavior requires true;
                  void m() {} }
                """
                ,"/A.java:2: warning: No modifiers are allowed prior to a also token",7
                ,"/A.java:2: warning: [strict-jml] Method m does not override parent class methods and so its specification may not begin with 'also'",14
                );
    }

    @Test public void testSpec8() {
    	expectedExit = 0;
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ pure also behavior requires true;
                  void m() {} }
                """
                ,"/A.java:2: warning: No modifiers are allowed prior to a also token",7
                ,"/A.java:2: warning: [strict-jml] Method m does not override parent class methods and so its specification may not begin with 'also'",12
                );
    }

    @Test public void testSpec9() {
        expectedExit = 0;
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ code also behavior requires true;
                  void m() {} }
                """
                ,"/A.java:2: warning: This code token is misplaced - it must be just prior to a behavior or example token",7
                );
    }

    @Test public void testSpec10() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ private public behavior requires true;
                  void m() {} }
                """
                ,"/A.java:2: error: illegal combination of modifiers: public and private",22
                );
    }

    @Test public void testSpec11() {
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  //@ private spec_protected public behavior requires true;
                  void m() {} }
                """
                ,"/A.java:2: error: illegal combination of modifiers: public and private", 37
                ,"/A.java:2: error: This JML modifier is not allowed for a specification case",15
                );
    }

    // FIXME - do we allow normal JML keywords in these contexts?

    @Test public void testQuantified() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ invariant (\\exists final Object o; o == null);
                  //@ invariant (\\exists \\readonly Object o; o == null);
                  //@ invariant (\\exists @Nullable Object o; o == null);
                  //@ invariant (\\exists @Pure Object o; o == null);
                  }
                """
                ,"/A.java:2: error: No Java modifiers are allowed in a quantified expression: final",26
                ,"/A.java:5: error: This JML modifier is not allowed for a quantified expression",26
                );
    }

    @Test public void testPurity() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                public class A{
                  void m4() {}
                  //@ strictly_pure
                  void m3() {}
                  //@ spec_pure
                  void m2() {}
                  //@ pure
                  void m1() {}
                }
                class B extends A {
                  //@ strictly_pure
                  void m4() {}
                  //@ strictly_pure
                  void m3() {}
                  //@ strictly_pure
                  void m2() {}
                  //@ strictly_pure
                  void m1() {}
                }
                class C extends A {
                  //@ spec_pure
                  void m4() {}
                  //@ spec_pure  // ERROR
                  void m3() {}
                  //@ spec_pure
                  void m2() {}
                  //@ spec_pure
                  void m1() {}
                }
                class D extends A {
                  //@ pure
                  void m4() {}
                  //@ pure
                  void m3() {}  // ERROR
                  //@ pure
                  void m2() {}  // ERROR
                  //@ pure
                  void m1() {}
                }
                class E extends A {
                  void m4() {}
                  void m3() {}
                  void m2() {}
                  void m1() {}
                }
                """
                ,"/A.java:24: error: A method must be at least as pure as a method it overrides: spec_pure vs. strictly_pure", 7
                ,"/A.java:4: error: Associated declaration: /A.java:24:", 7
                ,"/A.java:34: error: A method must be at least as pure as a method it overrides: pure vs. strictly_pure", 7
                ,"/A.java:4: error: Associated declaration: /A.java:34:", 7
                ,"/A.java:36: error: A method must be at least as pure as a method it overrides: pure vs. spec_pure", 7
                ,"/A.java:6: error: Associated declaration: /A.java:36:", 7
                );
    }

    @Test public void testPurityConflict() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*;
                public class A{
                  void m4() {}
                  //@ strictly_pure pure
                  void m3() {}
                  //@ spec_pure pure
                  void m2() {}
                  //@ pure spec_pure
                  void m1() {}
                  //@ spec_pure spec_pure
                  void m5() {}
                  //@ pure @SpecPure
                  void m6() {}
                  //@ @SpecPure @SpecPure
                  void m7() {}
                }
                """
                ,"/A.java:14: error: org.jmlspecs.annotation.SpecPure is not a repeatable annotation interface", 17 // why is this repeated later
                ,"/A.java:4: error: A declaration may not be both strictly_pure and pure", 21
                ,"/A.java:6: error: A declaration may not be both spec_pure and pure", 17
                ,"/A.java:8: error: A declaration may not be both spec_pure and pure", 12
                ,"/A.java:10: error: modifier spec_pure may not be repeated", 17
                ,"/A.java:10: error: Associated declaration: /A.java:10:", 7
                ,"/A.java:12: error: A declaration may not be both spec_pure and pure", 12
                ,"/A.java:14: error: modifier spec_pure may not be repeated", 17
                ,"/A.java:14: error: Associated declaration: /A.java:14:", 7
                );
    }

    @Test public void testSetComp() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ invariant null != new Object { final Integer i | i < 10 };
                  //@ invariant null != new Object { @Nullable Integer i | i < 10 };
                  //@ invariant null != new Object { @Pure Integer i | i < 10 };
                  //@ invariant null != new Object { \\readonly Integer i | i < 10 };
                  }
                """
                ,"/A.java:2: error: No Java modifiers are allowed in a set comprehension expression: final",36
                ,"/A.java:4: error: This JML modifier is not allowed for a set comprehension expression",38
                );
    }

    @Test public void testOld() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ old nullable Object o1 = null;
                  //@ old non_null Object o2 = null;
                  //@ old readonly Object o3 = null;
                  //@ old @Nullable Object o4 = null;
                  //@ old @Pure Object o5 = null;
                  //@ old pure Object o6 = null;
                  //@ old final Object o7 = null;
                  void m() {} }
                """
                ,"/A.java:6: error: This JML modifier is not allowed for a old clause declaration",11
                ,"/A.java:7: error: This JML modifier is not allowed for a old clause declaration",11
                ,"/A.java:8: error: No Java modifiers are allowed in a old clause declaration: final",11
                );
    }

    @Test public void testInvariant() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ invariant true;
                  //@ public invariant true;
                  //@ pure invariant true;
                  //@ private invariant true;
                  //@ public private invariant true;
                  //@ non_null invariant true;
                  //@ spec_public invariant true;
                  void m() {} }
                """
                ,"/A.java:4: error: This JML modifier is not allowed for a invariant clause", 7
                ,"/A.java:6: error: illegal combination of modifiers: public and private", 22
                ,"/A.java:7: error: This JML modifier is not allowed for a invariant clause", 7
                ,"/A.java:8: error: This JML modifier is not allowed for a invariant clause", 7
                );
    }

    @Test public void testInvariant2() {
    	expectedExit = 1;
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ int m() { return 0; }
                  //@ invariant (new A() { int m() { return 5; } }) != null;
                  void p() {} }
                """
                ,"/A.java:2: error: Object allocation is not permitted in specification expressions",18
                ,"/A.java:2: warning: A non-spec_pure method is being called where it is not permitted: A..()",18
                );
    }

    @Test public void testInvariant2a() {
    	expectedExit = 1;
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i){} int m() { return 0; }
                  //@ invariant (new A(1) { int m() { return 5; } }) != null;
                  void p() {} }
                """
                ,"/A.java:2: error: Object allocation is not permitted in specification expressions",18
                ,"/A.java:2: warning: A non-spec_pure method is being called where it is not permitted: A..(int)",18
                );
    }

    @Test public void testConstraint() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ constraint true;
                  //@ public constraint true;
                  //@ pure constraint true;
                  //@ private constraint true;
                  //@ public private constraint true;
                  //@ helper constraint true;
                  //@ spec_public constraint true;
                  void m() {} }
                """
                ,"/A.java:4: error: This JML modifier is not allowed for a constraint clause", 7
                ,"/A.java:6: error: illegal combination of modifiers: public and private", 22
                ,"/A.java:7: error: This JML modifier is not allowed for a constraint clause", 7
                ,"/A.java:8: error: This JML modifier is not allowed for a constraint clause", 7
                );
    }

    @Test public void testAxiom() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ axiom true;
                  //@ public axiom true; // ERROR
                  //@ pure axiom true; // ERROR
                  //@ private axiom true; // ERROR
                  //@ public private axiom true; // ERROR
                  //@ non_null axiom true; // ERROR
                  //@ spec_public axiom true; // ERROR
                  void m() {} }
                """
                ,"/A.java:3: error: These modifiers are not allowed here: public", 14
                ,"/A.java:4: error: This JML modifier is not allowed for a axiom clause", 7
                ,"/A.java:5: error: These modifiers are not allowed here: private", 15
                ,"/A.java:6: error: These modifiers are not allowed here: public private", 22
                ,"/A.java:7: error: This JML modifier is not allowed for a axiom clause", 7
                ,"/A.java:8: error: This JML modifier is not allowed for a axiom clause", 7
                );
    }

    @Test public void testInitially() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; public class A{ A(int i) {}
                  //@ initially true;
                  //@ public initially true;
                  //@ pure initially true;
                  //@ private initially true;
                  //@ public private initially true;
                  //@ non_null initially true;
                  //@ spec_public initially true;
                  //@ static initially true;
                  //@ instance initially true;
                  void m() {} }
                """
                ,"/A.java:4: error: This JML modifier is not allowed for a initially clause", 7
                ,"/A.java:6: error: illegal combination of modifiers: public and private", 22
                ,"/A.java:7: error: This JML modifier is not allowed for a initially clause", 7
                ,"/A.java:8: error: This JML modifier is not allowed for a initially clause", 7
                );
    }

    // TODO - test type parameters
    // TODO - test interaction between access and spec_public/protected
    // TODO - test instance and interaction with static
    // TODO - model methods in interfaces are not implicitly abstract and may be instance
    // TODO - non_null, nullable must have a return type

    // TODO - test initializers

    // Reports no errors because it does not reference Math
    @Test public void testBinaryModsNoRef() {
        addMockFile("$A/java/lang/StrictMath.jml",
                "package java.lang; public final class StrictMath {\n"
                +"//@ spec_public spec_protected\n"
                +"public int addExact(int x, int y);}");
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  boolean m() { return new Object().equals(null); } }
                """
                );
    }

    @Test public void testBinaryMods() {
        addMockFile("$A/java/lang/StrictMath.jml",
                "package java.lang; public final class StrictMath {\n"
                +"//@ spec_public spec_protected\n"
                +"public int addExact(int x, int y);}");
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  boolean m() { int i = StrictMath.addExact(5,6); } }
                """
                ,"/$A/java/lang/StrictMath.jml:2: error: A declaration may not be both spec_public and spec_protected",5
                ,"/$A/java/lang/StrictMath.jml:2: error: Associated declaration: /$A/java/lang/StrictMath.jml:2:", 17
                ,"/$A/java/lang/StrictMath.jml:2: warning: [jml-lint] There is no point to a declaration being both public and spec_protected",17
                ,"/$A/java/lang/StrictMath.jml:2: warning: [jml-lint] There is no point to a declaration being both public and spec_public",5
                ,"/$A/java/lang/StrictMath.jml:3: error: The method java.lang.StrictMath.addExact(int,int) in the specification matches a Java method with different modifiers: static",12
                );
    }

    @Test public void testBinaryModsNN() {
        addMockFile("$A/java/lang/StrictMath.jml",
                "package java.lang; /*@ non_null */ public class StrictMath {\n"
                +"public int addExact(int x, int y);}");
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  boolean m() {  int i = StrictMath.addExact(5,6); } }
                """
                ,"/$A/java/lang/StrictMath.jml:1: error: The type java.lang.StrictMath in the specification matches a Java type with different modifiers: final", 43
                ,"/$A/java/lang/StrictMath.jml:1: error: This JML modifier is not allowed for a type declaration",24
                ,"/$A/java/lang/StrictMath.jml:2: error: The method java.lang.StrictMath.addExact(int,int) in the specification matches a Java method with different modifiers: static",12
                );
    }

    // Checking for missing package declaration
    @Test public void testBinaryPackage1() {
        addMockFile("$A/java/lang/StrictMath.jml",
                "public class StrictMath {}\n");
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  boolean m() {  int i = StrictMath.addExact(5,6); } }
                """
                ,"/$A/java/lang/StrictMath.jml:1: error: Specification package does not match Java package: unnamed package vs. java.lang",2
                );
    }

    // Checking for incorrect package declaration
    @Test public void testBinaryPackage2() {
        addMockFile("$A/java/lang/StrictMath.jml",
        		"  package java.utils; \n public class StrictMath {}\n");
        helpTCText("A.java",
                """
                public class A{ A(int i) {}
                  boolean m() {  int i = StrictMath.addExact(5,6); } }
                """
                ,"/$A/java/lang/StrictMath.jml:1: error: Specification package does not match Java package: java.utils vs. java.lang",3
                );
    }

    @Test public void testQuery() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public class A{ @Query int m() { return 0; } }
                """
                );
    }

    @Test public void testSecret() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public class A{ /*@ secret model int a; */ @Secret("a") int m() { return 0; } }
                """
                );
    }

    @Test public void testSecret2() {
        helpTCText("t/A.java",
                """
                package t; import org.jmlspecs.annotation.*;
                 public class A{ @Secret("x") int m() { return 0; } //@ model secret int x;  }
                """
                );
    }

    @Test public void testAnnotations1() {
        JmlPretty.useJmlModifier = false;
        JmlPretty.useFullAnnotationTypeName = false;  // FIXME - not working?
        try {
            addMockFile("$A/A.jml","  public class A {}");
            expectedExit = 0;
            helpTCText("A.java",
                    """
                    import org.jmlspecs.annotation.*;
                    public @Pure class A{}
                    """,
                    "/A.java:2: warning: [jml-lint] Annotations in a .java file are superseded (and ignored) by the specifications in the corresponding .jml file: @Pure on class A", 8);
        } finally {
            // These are static; restore them for later tests in the same JVM
            JmlPretty.useJmlModifier = true;
            JmlPretty.useFullAnnotationTypeName = true;
        }
    }

    @Test
    public void testBadModifiers() {
        helpTCText("A.java",
                """
                package tt;
                /*@ nonnull_by_default*/ public class A {
                }
                """
                ,"/A.java:2: error: Unexpected or misspelled JML token: nonnull_by_default",5
                );
    }

    // FIXME - needs better error messages and better recovery
    @Test
    public void testBadModifiers2() {
        helpTCText("A.java",
                """
                package tt;
                public class A {
                  //@ requires a[i]>0;
                  public void m1bad(/*@ nonnull */ int[] a, int i) {
                  }
                }
                """
                ,"/A.java:4: error: Expected an identifier, found end of JML comment instead",33
                );
    }

    @Test
    public void testMisc() {
        helpTCText("A.java",
                """
                package tt;
                /* */ public class A {
                  //@ requires a[i]>0;
                  public void m1bad(int[] a, int i) {
                  }
                  //@ requires i >= 0 && i < a.length;
                  //@ requires a[i]>0;
                  public void m1good(int[] a, int i) {
                  }
                }
                """
                );
    }


    @Test public void testHelper1() {
        helpTCText("A.java","public class A{ /*@ helper */ void mzzz(){} }"
                ,"/A.java:1: error: A helper method must be private or pure or final: mzzz",21
                );
    }

    @Test public void testHelper2() {
        helpTCText("A.java","public class A{ /*@ helper protected */ void mzzz(){} }"
                ,"/A.java:1: error: A helper method must be private or pure or final: mzzz",21
                );
    }

    @Test public void testHelper3() {
        helpTCText("A.java","public class A{ /*@ helper public */ void mzzz(){} }"
                ,"/A.java:1: error: A helper method must be private or pure or final: mzzz",21
                );
    }

    @Test public void testHelper4() {
        helpTCText("A.java","public class A{ /*@ helper private */ void mzzz(){} }"
                );
    }

    @Test public void testHelper5() {
        helpTCText("A.java","public class A{ /*@ helper private spec_protected*/ void mzzz(){} }"
                ,"/A.java:1: error: A helper method must be private or pure or final: mzzz",21
                );
    }

    @Test public void testHelper6() {
        helpTCText("A.java","public class A{ /*@ helper private spec_public */ void m(){} }"
                ,"/A.java:1: error: A helper method must be private or pure or final: m",21
                );
    }

    @Test public void testHelper7() {
        helpTCText("A.java","public class A{ /*@ helper final */ void m(){} }"
                );
    }


    @Test public void testAnnotatedCast() {
        String s = "import org.jmlspecs.annotation.*; class A { void m() { var z = (@Nullable Object)null; }}";
        helpTCText("A.java",s);
    }

    @Test public void testAnnotatedCast1() {
        String s = "import org.jmlspecs.annotation.*; class A { void m() { var z = (@Nullable @Nullable Object)null; }}";
        helpTCText("A.java",s
                ,"/A.java:1: error: org.jmlspecs.annotation.Nullable is not a repeatable annotation interface", 75
                );
    }

    @Test public void testAnnotatedCast2() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; class A { void m() {
                 var z = (@NonNull @Nullable Object)null; }}
                """
                ,"/A.java:2: error: Entity has conflicting nullity annotations",11
                ,"/A.java:2: error: Associated declaration: /A.java:2:",20
                );
    }

    @Test public void testAnnotatedCast3() {
        helpTCText("A.java",
                """
                import org.jmlspecs.annotation.*; class A { void m() {
                 var z = (/*@ non_null*/  @Nullable Object)null; }}
                """
                ,"/A.java:2: error: Entity has conflicting nullity annotations",15
                ,"/A.java:2: error: Associated declaration: /A.java:2:",27
                );
    }


    // FIXME - also need to test this for when a .class file has a JML annotation that the spec file does not - is that tested for Java m
    // FIXME - these need implementing - error for the different in annotations
}
