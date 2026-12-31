// At the creation of an anonymous object, the specification of the superclass constructor is used (#1239)
public class TestJava {
    static class P {
        public int f;
        //@ requires x > 0;
        //@ ensures f == x;
        //@ pure
        public P(int x) { f = x; }
    }
    public static void post() {
        P p = new P(5) { };
        //@ check p.f == 5; // OK
        //@ check false; // ERROR
    }
    public static void initializers() {
        P p = new P(5) { public int g = 7; { f = 6; } };
        //@ check p.f == 6; // OK
        //@ check p.f == 5; // ERROR
    }

    // a protected constructor of a class in another package
    public static void protectedPost() {
        q.B b = new q.B(5) { };
        //@ check b.f == 5; // OK
        //@ check false; // ERROR
    }
    public static void protectedPre() {
        q.B b = new q.B(-5) { }; // ERROR
    }

    // the superclass constructor's body is what runs, so its code cases apply
    static class C {
        public int f;
        //@ public code normal_behavior
        //@   requires x > 0;
        //@   ensures f == x;
        //@ pure
        public C(int x) { f = x; }
    }
    public static void codePost() {
        C c = new C(5) { };
        //@ check c.f == 5; // OK
        //@ check false; // ERROR
    }
    public static void codePre() {
        C c = new C(-5) { }; // ERROR
    }

    static class G<E> {
        public E e;
        //@ ensures e == x;
        //@ pure
        public G(E x) { e = x; }
    }
    public static void generic(String s) {
        G<String> p = new G<String>(s) { };
        //@ check p.e == s; // OK
        G<String> q = new G<>(s) { };
        //@ check q.e == s; // OK
        //@ check false; // ERROR
    }

    static class X {
        //@ public normal_behavior
        //@   requires b;
        //@ also public exceptional_behavior
        //@   requires !b;
        //@   signals_only IllegalStateException;
        //@ pure
        public X(boolean b) { if (!b) throw new IllegalStateException(); }
    }
    public static void exceptional() {
        try {
            X x = new X(false) { };
            //@ unreachable; // OK
        } catch (IllegalStateException e) {
            //@ check false; // ERROR
        }
    }

    // effects of the superclass constructor
    public static int count;
    public static int other;
    static class N {
        //@ public normal_behavior
        //@   requires count < 100;
        //@   assignable count;
        //@   ensures count == \old(count) + 1;
        public N() { count++; }
    }
    //@ requires count == 0 && other == 0;
    public static void effects() {
        N n = new N() { };
        //@ check count == 1 && other == 0; // OK
        //@ check false; // ERROR
    }
    //@ requires count == 0;
    //@ assignable other;
    public static void frame() {
        N n = new N() { }; // ERROR
    }

    public static void library(Throwable c) {
        Exception e = new Exception("m", c, true, true) { };
        String m = e.getMessage();
        //@ check m != null && m.equals("m") && e.getCause() == c; // OK
        VirtualMachineError v = new VirtualMachineError("n") { };
        String n = v.getMessage();
        //@ check n != null && n.equals("n"); // OK
        //@ check false; // ERROR
    }

    // default constructors throw no exception (item 23 of #1451)
    static class S { }
    interface I { }
    //@ public normal_behavior
    public static void defaults() { // OK
        S s = new S() { };
        I i = new I() { };
    }
}
