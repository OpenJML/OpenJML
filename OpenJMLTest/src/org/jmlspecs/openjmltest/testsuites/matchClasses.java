package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Test;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class matchClasses  extends TCBase {

    @Override
    public void setUp() throws Exception {
        super.setUp();
    }

    /** Test something very simple with no errors*/
    @Test public void testSimple() {
        helpTCText("$A/A.java",
                "public class A {  } class B {}");
    }
    
    @Test public void testDuplicate() {
        helpTCText("$A/A.java",
                "public class A {  } class A {}"
                ,"/$A/A.java:1: error: duplicate class: A",21
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.java:1:",8
                );
    }
    
    @Test public void testModel() {
        helpTCText("$A/A.java",
                "public class A {  } /*@ model class B {} */"
                );
    }
    
    @Test public void testModelB() {
        helpTCText("$A/A.java",
                "public class A {  } /*@ class B {}*/ "
                ,"/$A/A.java:1: error: A method or type declaration within a JML annotation must be model: B",25
                );
    }
    
    @Test public void testModelC() {
        helpTCText("$A/A.java",
                "public class A {  } /*@ model */ class B {}"
                ,"/$A/A.java:1: error: A Java declaration (not within a JML annotation) may not be either ghost or model: B",25
                );
    }
    
    @Test public void testModelDup() {
        helpTCText("$A/A.java",
                "public class A {  } /*@ model  class A {} */"
                ,"/$A/A.java:1: error: duplicate class: A",32
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.java:1:",8
                );
    }

    @Test public void testJmlSimple() {
        addMockFile("$A/A.jml", "public class A {  } class B {}");
        helpTCText("$A/A.java",
                "public class A {  } class B {}");
    }
    
    @Test public void testJmlNoMatch() {
        addMockFile("$A/A.jml", "public class A {  } class B {}");
        helpTCText("$A/A.java",
                "public class A {  } "
                ,"/$A/A.jml:1: error: There is no class to match this Java declaration in the specification file: B",21
                );
    }
    
    @Test public void testJmlExtra() {
        addMockFile("$A/A.jml", "public class A {  } ");
        helpTCText("$A/A.java",
                "public class A {  } class B {}"
                );
    }
    
    @Test public void testJmlDupIgnored() {
        addMockFile("$A/A.jml", "public class A {  } ");
        helpTCText("$A/A.java",
                "public class A {  } /*@ model class A {} */");
    }
    
    @Test public void testJmlDup() {
        addMockFile("$A/A.jml", "public class A {  } class A {}");
        helpTCText("$A/A.java",
                "  public class A {  } "
                ,"/$A/A.jml:1: error: duplicate class: A",21
                ,"/$A/A.jml:1: error: Associated declaration: /$A/A.jml:1:",8
                );
    }
    
    @Test public void testJmlDup2() {
        addMockFile("$A/A.jml", "public class A {  } \n/*@ model class A {} */");
        helpTCText("$A/A.java",
                "  public class A {  } "
                ,"/$A/A.jml:2: error: This JML class declaration conflicts with an existing Java class with the same name: A",11
                ,"/$A/A.jml:1: error: Associated declaration: /$A/A.jml:2:",8
                );
    }
    
    @Test public void testJmlDup3() {
        addMockFile("$A/A.jml", "public class A {  } \n/*@ class A {} */");
        helpTCText("$A/A.java",
                "public class A {  } "
                ,"/$A/A.jml:2: error: This JML class declaration conflicts with an existing Java class with the same name: A",5
                ,"/$A/A.jml:1: error: Associated declaration: /$A/A.jml:2:",8
                );
    }
    
    @Test public void testJmlMatch() {
        addMockFile("$A/A.jml", "public class A {  } /*@ model class B {} */");
        helpTCText("$A/A.java",
                "  public class A {  } class B {}"
                ,"/$A/A.jml:1: error: This JML class declaration conflicts with an existing Java class with the same name: B",31
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:",23 
                );
    }
    
    @Test public void testJmlModel() {
        addMockFile("$A/A.jml", "public class A {  } /*@ model class B {} */");
        helpTCText("$A/A.java",
                "public class A {  } "
                );
    }
    
    @Test public void testJmlModel2() {
        addMockFile("$A/A.jml", "public class A {  } /*@  class B {} */");
        helpTCText("$A/A.java",
                "public class A {  } "
                ,"/$A/A.jml:1: error: A method or type declaration within a JML annotation must be model: B",26
                );
    }
    
    @Test public void testJmlModel3() {
        addMockFile("$A/A.jml", "public class A {  } /*@ model */ class B {} ");
        helpTCText("$A/A.java",
                "public class A {  } "
                ,"/$A/A.jml:1: error: There is no class to match this Java declaration in the specification file: B",34
                );
    }
    
    @Test public void testSimpleField() {
        helpTCText("$A/A.java",
                "public class A { int j; } ");
    }
    
    @Test public void testSimpleFieldDup() {
        helpTCText("$A/A.java",
                "public class A { int j; int j; } "
                ,"/$A/A.java:1: error: variable j is already defined in class A",29
                );
    }
    
    @Test public void testSimpleFieldModelDup() {
        helpTCText("$A/A.java",
                "public class A { int j; \n/*@ model int j; */ } "
                ,"/$A/A.java:2: error: variable j is already defined in class A",15
                );
    }
    
    @Test public void testSimpleFieldModelDup2() {
        helpTCText("$A/A.java",
                "public class A { int j; \n/*@ model */ int j;} "
        		,"/$A/A.java:2: error: variable j is already defined in class A", 18
                ,"/$A/A.java:2: error: A Java declaration (not within a JML annotation) may not be either ghost or model: A.j", 5
                );
    }
    
    @Test public void testSimpleFieldModelDup3() {
        helpTCText("$A/A.java",
                "public class A { int j; \n/*@  int j; */} "
                ,"/$A/A.java:2: error: variable j is already defined in class A",10
                ,"/$A/A.java:2: error: A declaration within a JML annotation must be either ghost or model: A.j",10
                );
    }
    
    @Test public void testJmlSimpleField() {
        addMockFile("$A/A.jml", "public class A { int j; }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                );
    }
    
    @Test public void testJmlSimpleFieldTypeError() {
        addMockFile("$A/A.jml", "public class A { double j; }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                ,"/$A/A.jml:1: error: Type of field A.j in specification differs from type in source/binary: double vs. int",18
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:",22
                );
    }
    
    @Test public void testJmlSimpleFieldDup() {
        addMockFile("$A/A.jml", "public class A { /*@ model int j; */ }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                ,"/$A/A.jml:1: error: This JML field declaration conflicts with an existing field with the same name: A.j",32
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:",22
                );
    }
    
    @Test public void testJmlSimpleFieldDup2() {
        addMockFile("$A/A.jml", "public class A { int j; /*@ model int j; */ }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
        		,"/$A/A.jml:1: error: This JML field declaration conflicts with an existing field with the same name: A.j",39
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:",22
                );
    }
    
    @Test public void testJmlSimpleFieldDup4() {
        addMockFile("$A/A.jml", "public class A { int j; \n/*@ model */ int j; }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                ,"/$A/A.jml:2: error: This specification declaration of field A.j has the same name as a previous field declaration",18
                ,"/$A/A.jml:1: error: Associated declaration: /$A/A.jml:2:",22
                );
    }
    
    @Test public void testJmlSimpleFieldDup3() {
        addMockFile("$A/A.jml", "public class A { \n/*@ int jjjj; */ }");
        helpTCText("$A/A.java",
                "public class A { int jjjj; } "
        		,"/$A/A.jml:2: error: This JML field declaration conflicts with an existing field with the same name: A.jjjj", 9
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:2:", 22
                );
    }
    
    @Test public void testJmlSimpleFieldNoMatch() {
        addMockFile("$A/A.jml", "public class A { int k; }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                ,"/$A/A.jml:1: error: There is no field to match this Java declaration in the specification file: A.k",22
                );
    }
    
    @Test public void testJmlSimpleFieldNoMatchOK() {
        addMockFile("$A/A.jml", "public class A { /*@ model int k; */ }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                );
    }
    
    @Test public void testJmlSimpleFieldNoMatch2() {
        addMockFile("$A/A.jml", "public class A { /*@  int k; */ }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
                ,"/$A/A.jml:1: error: A declaration within a JML annotation must be either ghost or model: A.k",27
                ); // FIXME - missing the missing model complaint
    }
    
    @Test public void testJmlSimpleFieldNoMatch3() {
        addMockFile("$A/A.jml", "public class A { /*@ model */ int k; }");
        helpTCText("$A/A.java",
                "public class A { int j; } "
        		,"/$A/A.jml:1: error: There is no field to match this Java declaration in the specification file: A.k", 35
                );
    }
    
    @Test public void testSimpleMethod() {
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;} } ");
    }
    
    @Test public void testSimpleMethodDup() {
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;} int j(){return 0;} } "
                ,"/$A/A.java:1: error: method j() is already defined in class A",41
                );
    }
    
    @Test public void testSimpleMethodModelDup() {
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  \n/*@ model int j(){return 0;}  */ } "
                ,"/$A/A.java:2: error: method j() is already defined in class A",15
                );
    }
    
    @Test public void testSimpleMethodModelDup2() {
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  \n/*@ model */ int j(){return 0;} } "
                ,"/$A/A.java:2: error: method j() is already defined in class A",18
                ,"/$A/A.java:2: error: A Java method declaration must not be marked model: A.j()",5
                );
    }
    
    @Test public void testSimpleMethodModelDup3() {
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  \n/*@ int j(){return 0;}  */} "
                ,"/$A/A.java:2: error: method j() is already defined in class A",9
                ,"/$A/A.java:2: error: A JML method declaration must be marked model: A.j()",9 // Duplicate ignored in Java 8
                );
    }
    
    @Test public void testJmlSimpleMethod() {
        addMockFile("$A/A.jml", "public class A { int j();  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                );
    }
    
    @Test public void testJmlSimpleMethodWithBody() {
        addMockFile("$A/A.jml", "public class A { int j(){return 0;}  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:1: error: The specification of the method A.j() must not have a body",25
                );
    }
    
    @Test public void testJmlSimpleMethodTypeError() {
        addMockFile("$A/A.jml", "public class A { double j();  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:1: error: The result type of method A.j() in the specification differs from the type in the source/binary: double vs. int",18
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:", 22
                );
    }
    
    // Result types using the method's own type parameters match, including under a different name (#1136)
    @Test public void gitbug1136_JmlGenericMethodResult() {
        addMockFile("$A/A.jml", "import java.util.List; public class A<E> { <T> T id(T x); <T> List<T> wrap(T x); <T> T[] arr(T[] a); "
                + "<T extends Comparable<T>> T max(T a, T b); <T> T ren(T x); <T> E cls(T x); }");
        helpTCText("$A/A.java",
                "import java.util.List; public class A<E> { <T> T id(T x){return x;} <T> List<T> wrap(T x){return null;} <T> T[] arr(T[] a){return a;} "
                + "<T extends Comparable<T>> T max(T a, T b){return a;} <T> T ren(T x){return x;} <T> E cls(T x){return null;} } "
                );
    }

    // A result type that differs only in which type parameter or type argument it uses is still an error (#1136)
    @Test public void gitbug1136_JmlGenericMethodResultError() {
        addMockFile("$A/A.jml", "import java.util.List; public class A { <T,U> U first(T x, U y); <T> List<String> wrap(T x); }");
        helpTCText("$A/A.java",
                "import java.util.List; public class A { <T,U> T first(T x, U y){return x;} <T> List<T> wrap(T x){return null;} } "
                ,"/$A/A.jml:1: error: The result type of method A.<T,U>first(T,U) in the specification differs from the type in the source/binary: U vs. T",47
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:", 49
                ,"/$A/A.jml:1: error: The result type of method A.<T>wrap(T) in the specification differs from the type in the source/binary: java.util.List<java.lang.String> vs. java.util.List<T>",74
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:", 88
                );
    }

    // A method type parameter must have the same name as in the Java declaration (#1136)
    @Test public void gitbug1136_MethodTypeParamName() {
        addMockFile("$A/A.jml", "public class A { <S> S ren(S x); <T,V> int two(T x, V y); }");
        helpTCText("$A/A.java",
                "public class A { <T> T ren(T x){return x;} <T,U> int two(T x, U y){return 0;} } "
                ,"/$A/A.jml:1: error: The specification of method A.<T>ren(T) has a type parameter named S but the Java declaration has that type parameter named T",19
                ,"/$A/A.jml:1: error: The specification of method A.<T,U>two(T,U) has a type parameter named V but the Java declaration has that type parameter named U",37
                );
    }

    // A .jml method with type parameters does not match a Java method without them (#1136)
    @Test public void gitbug1136_MatchTypeParamCount() {
        addMockFile("$A/A.jml", "public class A { <T> int f(); }");
        helpTCText("$A/A.java",
                "public class A { int f(){return 0;} } "
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.<T>f()",26
                );
    }

    // A .jml parameter of a concrete type does not match a Java parameter typed by a type variable (#1136)
    @Test public void gitbug1136_MatchTypeVarParam() {
        addMockFile("$A/A.jml", "public class A { int h(Object x); }");
        helpTCText("$A/A.java",
                "public class A { <T> int h(T x){return 0;} } "
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.h(java.lang.Object)",22
                );
    }

    // A .jml parameter type narrower than the Java one does not match (#1136)
    @Test public void gitbug1136_MatchNarrowerParam() {
        addMockFile("$A/A.jml", "public class A { int k(String s); }");
        helpTCText("$A/A.java",
                "public class A { int k(Object s){return 0;} } "
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.k(java.lang.String)",22
                );
    }

    // A model method overloading a Java method with a wider parameter type is not a conflict (#1136)
    @Test public void gitbug1136_ModelOverload() {
        addMockFile("$A/A.jml", "public class A { int k(Object s); /*@ model int k(String s) { return 1; } */ }");
        helpTCText("$A/A.java",
                "public class A { int k(Object s){return 0;} } "
                );
    }

    @Test public void testJmlSimpleMethodTypeError2() {
        addMockFile("$A/A.jml", "public class A { int j(int k);  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.j(int)",22
                );
    }
    
    @Test public void testJmlSimpleMethodDup() {
        addMockFile("$A/A.jml", "public class A { /*@ model int j(){return 0;}  */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:1: error: This JML method declaration conflicts with an existing method with the same signature: A.j()",32
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:1:", 22
                );
    }
    
    @Test public void testJmlSimpleMethodDup2() {
        addMockFile("$A/A.jml", "public class A { int j(); \n/*@ model int j(){return 0;}  */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
        		,"/$A/A.jml:2: error: This JML method declaration conflicts with an existing method with the same signature: A.j()", 15
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:2:", 22
                );
    }
    
    @Test public void testJmlSimpleMethodDup4() {
        addMockFile("$A/A.jml", "public class A { int j();  \n/*@ model */ int j(){return 0;}  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;} } "
                ,"/$A/A.jml:2: error: Method j() is already defined in class A",18
                ,"/$A/A.jml:1: error: Associated declaration: /$A/A.jml:2:", 22
                );
    }
    
    @Test public void testJmlSimpleMethodDup5() {
        addMockFile("$A/A.jml", "public class A { int j();  \n/*@ model */ int j(int k){return 0;}  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;} } "
                ,"/$A/A.jml:2: error: There is no method to match this Java declaration in the specification file: A.j(int)",18
                );
    }
    
    @Test public void testJmlSimpleMethodDup3() {
        addMockFile("$A/A.jml", "public class A { \n/*@ int j();  */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
        		,"/$A/A.jml:2: error: This JML method declaration conflicts with an existing method with the same signature: A.j()",9
                ,"/$A/A.java:1: error: Associated declaration: /$A/A.jml:2:",22
                );
    }
    
    @Test public void testJmlSimpleMethodNoMatch() {
        addMockFile("$A/A.jml", "public class A { int k(){return 0;}  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:1: error: There is no method to match this Java declaration in the specification file: A.k()",22
                );
    }
    
    @Test public void testJmlSimpleMethodNoMatchOK() {
        addMockFile("$A/A.jml", "public class A { /*@ model int k();  */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                );
    }
    
    @Test public void testJmlSimpleMethodNoMatch2() {
        addMockFile("$A/A.jml", "public class A { \n/*@  int k(){return 0;}  */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:2: error: A JML method declaration must be marked model: A.k()",10 
               // ,"/$A/A.jml:2: error: The specification of the method A.k() must not have a body",13 // FIXME
                );
    }
    
    @Test public void testJmlSimpleMethodNoMatch3() {
        addMockFile("$A/A.jml", "public class A { \n/*@ model */ int k(){return 0;}  }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;}  } "
                ,"/$A/A.jml:2: error: There is no method to match this Java declaration in the specification file: A.k()",18
                );
    }
    
    @Test public void testJmlMethodIgnored() {
        addMockFile("$A/A.jml", "public class A { \n/*@ model int k(){return 0;} */ }");
        helpTCText("$A/A.java",
                "public class A { int j(){return 0;} \n/*@ model int j(); */ } "
                );
    }
    
    @Test public void testJmlFieldIgnored() {
        addMockFile("$A/A.jml", "public class A { \n int j; /*@ model int k; */ }");
        helpTCText("$A/A.java",
                "public class A { int j; \n/*@ model int j; */ } "
                );
    }
    

    // FIXME - need all these corresponding tests for nested classes
}

