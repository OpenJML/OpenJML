package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** ESC use of explicitly sealed classes and interfaces (#1259); enums are tested elsewhere. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escsealed extends EscBase {

    // Formerly escnew.testSealed
    @Test
    public void testSealed() {
        helpEsc("A", """
                class A {
                    sealed interface Animal permits Dog, Cat {}
                    record Dog(String name) implements Animal {}
                    record Cat(String name) implements Animal {}

                    //@ requires a != null;
                    void greet(Animal a) {
                        //@ assert a instanceof Dog || a instanceof Cat;
                    }
                }
                """);
    }

    @Test
    public void gitbug1259_missingCase() {
        helpEsc("A", """
                class A {
                    sealed interface Animal permits Dog, Cat {}
                    record Dog(String name) implements Animal {}
                    record Cat(String name) implements Animal {}

                    //@ requires a != null;
                    void greet(Animal a) {
                        //@ assert a instanceof Dog;
                    }
                }
                """
                ,"/A.java:8: verify: The prover cannot establish an assertion (Assert) in method greet", 13
                );
    }

    @Test
    public void gitbug1259_implicitPermits() {
        helpEsc("A", """
                class A {
                    sealed interface Animal {}
                    final class Dog implements Animal {}
                    final class Cat implements Animal {}

                    //@ requires a != null;
                    void greet(Animal a) {
                        //@ assert a instanceof Dog || a instanceof Cat;
                    }
                }
                """);
    }

    @Test
    public void gitbug1259_nonSealedSubclass() {
        helpEsc("A", """
                class A {
                    sealed interface S permits F, B {}
                    final class F implements S {}
                    non-sealed class B implements S {}
                    class C extends B {}

                    //@ requires o instanceof S && !(o instanceof F);
                    void m(Object o) {
                        //@ assert o instanceof B;
                    }

                    //@ requires c != null;
                    void mc(C c) {
                        S s = c;
                        //@ assert !(s instanceof F);
                    }
                }
                """);
    }

    @Test
    public void gitbug1259_chain() {
        helpEsc("A", """
                class A {
                    sealed interface S permits T, B {}
                    sealed interface T extends S permits T1, T2 {}
                    record T1() implements T {}
                    record T2() implements T {}
                    record B() implements S {}

                    //@ requires s != null;
                    void m(S s) {
                        //@ assert s instanceof T1 || s instanceof T2 || s instanceof B;
                    }
                }
                """);
    }

    // A sealed class that is not abstract may have instances whose dynamic type is the class itself
    @Test
    public void gitbug1259_concreteClass() {
        helpEsc("A", """
                class A {
                    static sealed class S permits F {}
                    static final class F extends S {}
                    static abstract sealed class AS permits G {}
                    static final class G extends AS {}

                    //@ requires s != null;
                    void m(S s) {
                        //@ assert s instanceof F;
                    }

                    //@ requires s != null;
                    void ma(AS s) {
                        //@ assert s instanceof G;
                    }
                }
                """
                ,"/A.java:9: verify: The prover cannot establish an assertion (Assert) in method m", 13
                );
    }

    @Test
    public void gitbug1259_generic() {
        helpEsc("A", """
                class A {
                    sealed interface Result<T> permits Ok, Err {}
                    record Ok<T>(T value) implements Result<T> {}
                    record Err<T>(String msg) implements Result<T> {}

                    //@ requires r != null;
                    void m(Result<Integer> r) {
                        //@ assert r instanceof Ok<Integer> || r instanceof Err<Integer>;
                    }
                }
                """);
    }

    @Test
    public void gitbug1259_typeof() {
        helpEsc("A", """
                class A {
                    sealed interface Animal permits Dog, Cat {}
                    record Dog(String name) implements Animal {}
                    record Cat(String name) implements Animal {}

                    //@ requires a != null;
                    void greet(Animal a) {
                        //@ assert \\typeof(a) <:= \\type(Dog) || \\typeof(a) <:= \\type(Cat);
                    }
                }
                """);
    }

    // The sealed axioms must not make the logic inconsistent
    @Test
    public void gitbug1259_consistent() {
        helpEsc("A", """
                class A {
                    sealed interface S permits T, B {}
                    sealed interface T extends S permits T1, T2 {}
                    record T1() implements T {}
                    record T2() implements T {}
                    static non-sealed class B implements S {}

                    //@ requires s != null;
                    //@ ensures false;
                    void m(S s) {
                        boolean b = s instanceof T1 || s instanceof T2 || s instanceof B;
                    }
                }
                """
                ,"/A.java:10: verify: The prover cannot establish an assertion (Postcondition: /A.java:9:) in method m", 10
                ,"/A.java:9: verify: Associated declaration: /A.java:10:", 9
                );
    }

    // Library classes: sealed in their class files, though the .jml files omit sealed/permits
    @Test
    public void gitbug1259_buffer() {
        helpEsc("A", """
                import java.nio.*;
                class A {
                    //@ requires b != null;
                    void m(Buffer b) {
                        //@ assert b instanceof ByteBuffer || b instanceof CharBuffer || b instanceof DoubleBuffer || b instanceof FloatBuffer || b instanceof IntBuffer || b instanceof LongBuffer || b instanceof ShortBuffer;
                    }
                }
                """);
    }

    // InetAddress is sealed but not abstract, so an InetAddress may be neither an Inet4Address nor an Inet6Address
    @Test
    public void gitbug1259_inetAddress() {
        helpEsc("A", """
                import java.net.*;
                class A {
                    //@ requires a != null && !(a instanceof Inet4Address);
                    void m(InetAddress a) {
                        //@ assert a instanceof Inet6Address || \\typeof(a) == \\type(InetAddress);
                    }

                    //@ requires a != null && !(a instanceof Inet4Address);
                    void mbad(InetAddress a) {
                        //@ assert a instanceof Inet6Address;
                    }
                }
                """
                ,"/A.java:10: verify: The prover cannot establish an assertion (Assert) in method mbad", 13
                );
    }

    // A constructor of an abstract class does not assume \\typeof(this) is that class, which would be a contradiction
    @Test
    public void gitbug1259_abstractConstructor() {
        helpEsc("A", """
                class A {
                    static abstract sealed class S permits F {
                        int x;
                        //@ ensures x == 1;
                        S() { x = 1; }
                        //@ ensures false;
                        S(int y) { x = y; }
                    }
                    static final class F extends S { F() { super(); } }
                }
                """
                ,"/A.java:7: verify: The prover cannot establish an assertion (Postcondition: /A.java:6:) in method S", 9
                ,"/A.java:6: verify: Associated declaration: /A.java:7:", 13
                );
    }

    // No object's dynamic type is an interface or abstract class, sealed or not; anonymous classes, lambdas and
    // method references must not contradict that (the 'assert false' lines must fail)
    @Test
    public void gitbug1259_concreteObjects() {
        helpEsc("A", """
                class A {
                    interface I { void m(); }
                    static abstract class AC { abstract void m(); }
                    //@ requires i != null;
                    void m1(I i) {
                        //@ assert \\typeof(i) != \\type(I);
                    }
                    //@ requires a != null;
                    void m2(AC a) {
                        //@ assert \\typeof(a) != \\type(AC);
                    }
                    //@ requires l != null;
                    void m7(java.util.List<String> l) {
                        //@ assert \\typeof(l) != \\type(java.util.List<String>);
                    }
                    void m3() {
                        I i = new I() { public void m() {} };
                        //@ assert false;
                    }
                    void m4() {
                        AC a = new AC() { void m() {} };
                        //@ assert false;
                    }
                    void m5() {
                        Runnable r = () -> {};
                        //@ assert false;
                    }
                    void m6() {
                        java.util.function.Supplier<Object> s = Object::new;
                        //@ assert false;
                    }
                }
                """
                ,"/A.java:18: verify: The prover cannot establish an assertion (Assert) in method m3", 13
                ,"/A.java:22: verify: The prover cannot establish an assertion (Assert) in method m4", 13
                ,"/A.java:26: verify: The prover cannot establish an assertion (Assert) in method m5", 13
                ,"/A.java:30: verify: The prover cannot establish an assertion (Assert) in method m6", 13
                );
    }

    // A constructor may run for a subclass object (through super(...)), so \\typeof(this) is only a subtype of
    // its class, unless the class is final; after 'new C()' the dynamic type is exactly C
    @Test
    public void gitbug1259_constructorTypeof() {
        helpEsc("A", """
                class A {
                    static class B {
                        B() {
                            //@ assert \\typeof(this) <:= \\type(B);
                            //@ assert \\typeof(this) == \\type(B);
                        }
                    }
                    static final class F {
                        F() {
                            //@ assert \\typeof(this) == \\type(F);
                        }
                    }
                    void m() {
                        B b = new B();
                        //@ assert \\typeof(b) == \\type(B);
                    }
                }
                """
                ,"/A.java:5: verify: The prover cannot establish an assertion (Assert) in method B", 17
                );
    }

    // The specs of these sealed, non-abstract JDK classes do not exclude an object whose dynamic type is the class
    // itself (#1265, closed as intended): the *Bad assertions must fail. Console and IllegalFormatException each
    // permit an inaccessible subclass, so only InetAddress has the positive (exhaustive) case.
    @Test
    public void gitbug1265() {
        helpEsc("A", """
                import java.io.*;
                import java.net.*;
                import java.util.*;
                class A {
                    //@ requires a != null && !(a instanceof Inet4Address);
                    void inet(InetAddress a) {
                        //@ assert a instanceof Inet6Address || \\typeof(a) == \\type(InetAddress);
                    }
                    //@ requires a != null;
                    void inetBad(InetAddress a) {
                        //@ assert \\typeof(a) != \\type(InetAddress);
                    }
                    //@ requires c != null;
                    void consoleBad(Console c) {
                        //@ assert \\typeof(c) != \\type(Console);
                    }
                    //@ requires e != null;
                    void formatBad(IllegalFormatException e) {
                        //@ assert \\typeof(e) != \\type(IllegalFormatException);
                    }
                }
                """
                ,"/A.java:11: verify: The prover cannot establish an assertion (Assert) in method inetBad", 13
                ,"/A.java:15: verify: The prover cannot establish an assertion (Assert) in method consoleBad", 13
                ,"/A.java:19: verify: The prover cannot establish an assertion (Assert) in method formatBad", 13
                );
    }
}
