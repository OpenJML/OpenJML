package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.TCBase;
import org.junit.Test;

@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
public class generics extends TCBase {

    /** The test specs path; the separator is ';' on Windows (#1035) */
    static final String SPECS_PATH = String.join(java.io.File.pathSeparator, "$A", "$B", "$CP");

    /** Test something very simple with no errors*/
    @Test
    public void testSimpleGeneric() {
        addMockFile("$A/A.jml","public class A<T> { /*@ non_null*/ T t; /*@ non_null pure*/ T item(); }");
        helpTCText("A.java","public class A<T> { T t; T item() { return t; }}");
    }

    /** Test with a binary class*/
    @Test
    public void testBinaryGeneric() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util; public interface ListIterator<E> extends java.util.Iterator<E> { /*@ also public behavior requires true; */ @Override public boolean hasNext(); }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t() { return null; }}");
    }

    /** Test mismatched type parameters*/
    @Test
    public void testSimpleGeneric1() {
        addMockFile("$A/A.jml","public class A {  }");
        helpTCText("A.java","public class A<T> { T t; T item() { return t; }}"
                ,"/$A/A.jml:1: error: The type A in the specification matches a Java type A<T> with a different number of type arguments",8
                ,"/A.java:1: error: Associated declaration: /$A/A.jml:1:",8
                );
    }

    /** Test with a binary class*/
    @Test
    public void testBinaryGeneric2() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util;\npublic interface ListIterator extends java.lang.Iterator { /*@ public behavior requires true; */ public boolean hasNext(); }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                ,"/$A/java/util/ListIterator.jml:2: error: The type ListIterator in the specification matches a Java type java.util.ListIterator<E> with a different number of type arguments",8
                );
    }

    /** Test with a binary class*/ // OK
    @Test
    public void testBinaryGeneric3() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util;\npublic interface ListIterator<E> extends java.util.Iterator<E> {  }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                );
    }

    /** Test with a binary class - type name not matching*/ // FIXME -- with Z not found, the model field \seq<Z> still shows symbols without errors, but isJmlType() is false
    @Test
    public void testBinaryGeneric3c() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util;\npublic interface ListIterator<E> extends java.util.Iterator<Z> {  }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                ,"/$A/java/util/ListIterator.jml:2: error: cannot find symbol\n  symbol: class Z",61
                );
    }

    /** Test with a binary class - mismatched names*/
    @Test
    public void testBinaryGeneric3b() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util;\npublic interface ListIterator<Z> extends java.util.Iterator<Z> {  }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                ,"/$A/java/util/ListIterator.jml:2: error: The specification type named ListIterator (java.util.ListIterator) has a type parameter named Z but the Java declaration has that type parameter named E",31
                );
    }

    /** Test with a binary class -- wrong package*/
    @Test
    public void testBinaryGeneric3a() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","public interface ListIterator<Z> extends java.util.Iterator<Z> {  }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                ,"/$A/java/util/ListIterator.jml:1: error: Specification package does not match Java package: unnamed package vs. java.util",2
                );
    }

    /** Test with a binary class*/
    @Test
    public void testBinaryGeneric4() {
        addOptions("--specs-path", SPECS_PATH);
        addMockFile("$A/java/util/ListIterator.jml","package java.util;\npublic interface ListIterator<E,Z> extends java.util.Iterator<E> {  }");
        helpTCText("A.java","public class A<X> { java.util.ListIterator<X> t; }"
                ,"/$A/java/util/ListIterator.jml:2: error: The type ListIterator<E,Z> in the specification matches a Java type java.util.ListIterator<E> with a different number of type arguments",8
                );
    }
    
    @Test
    public void testMethod() {
        helpTCText("A.java",
                """
                public class A<X> {
                  <T>T doit(T t) { return t; } }
                """
                );

    }

    @Test
    public void testMethod2() {
        addMockFile("$A/java/util/Vector.jml","package java.util;\npublic class Vector<E> extends java.util.AbstractList<E> implements java.util.List<E>, java.util.RandomAccess, java.lang.Cloneable, java.io.Serializable { \npublic <T> T[] toArray(T[] t); }");
        // Vector.toArray(T[]) is synchronized in the binary but not in this specification (checked since #1015)
        helpTCText("A.java","public class A<X> { java.util.Vector<X> t; }"
                ,"/$A/java/util/Vector.jml:3: error: The method java.util.Vector.<T>toArray(T[]) in the specification matches a Java method with different modifiers: synchronized",16
                );
        
    }
    
    @Test
    public void testForEach1() {
        helpTCText("A.java",
                """
                 class A { void m(java.util.List<Integer> list) {
                 //@ loop_invariant o != null; decreasing 6;
                 for (Integer o: list) {}
                }}
                """
                );
    }


    @Test
    public void testForEach2() {
        helpTCText("A.java",
                """
                 class A { void m(Integer[] list) {
                 //@ loop_invariant o != 0; decreasing 6;
                 for (Integer o: list) {}
                }}
                """
                );
    }


    @Test
    public void testForEach3() {
        helpTCText("A.java",
                """
                 class A { void m(java.util.List<Integer> list) {
                 //@ loop_invariant o != 0; decreasing 6;
                 for (int o: list) {}
                }}
                """
                );
    }

    @Test
    public void testForEach4() {
        helpTCText("A.java",
                """
                 class A { void m(Integer[] list) {
                 //@ loop_invariant o != 0; decreasing 6;
                 for (int o: list) {}
                }}
                """
                );
    }

    /** A generic method returning a bare type variable, called where the target type differs from the
     *  inferred type, must type-check as in javac (#784) */
    @Test
    public void testInferReturnTypeVar() {
        helpTCText("A.java",
                """
                import java.util.Iterator;
                class Box<E> { E v; }
                public class A {
                    static <E> E get(Box<E> b) { return b.v; }
                    static <E> E next(Iterator<E> it) { return it.next(); }
                    void statement(Box<String> b) { get(b); }
                    Object widened(Box<String> b) { Object o = get(b); return o; }
                    Object wildcard(Box<?> b) { return get(b); }
                    Object bounded(Box<? extends String> b) { return get(b); }
                    <T> Object typevar(Box<T> b) { Object o = get(b); return o; }
                    Object library(Iterator<?> it) { return next(it); }
                    String exact(Box<String> b) { return get(b); }
                }
                """
                );
    }

    /** JUnit-style assertThrows as a statement: T fixed by Class<T>, lambda argument (#1169) */
    @Test
    public void testInferReturnTypeVarLambda() {
        helpTCText("A.java",
                """
                import java.io.IOException;
                public class A {
                    interface Executable { void execute() throws Throwable; }
                    static <T extends Throwable> T assertThrows(Class<T> c, Executable e) { return null; }
                    void m() {
                        assertThrows(IOException.class, () -> { throw new IOException(); });
                    }
                }
                """
                );
    }
}
