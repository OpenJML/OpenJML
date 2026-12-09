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

    // A constructor of an abstract class does not assume \\typeof(this) is that class, which the sealed axioms contradict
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
}
