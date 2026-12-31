// The variable arguments of a constructor are collected into an array (#1546)
public class TestJava {
    public static class B {
        public int k;
        //@ requires a.length < 3;
        //@ ensures k == a.length;
        //@ pure
        public B(String s, int... a) { k = a.length; }
    }
    public static class W {
        public int[] r;
        //@ ensures r == a;
        //@ pure
        public W(int... a) { r = a; }
    }
    record R(int... a) { }

    public class I {
        public int k;
        //@ ensures k == a.length;
        //@ pure
        public I(int... a) { k = a.length; }
    }

    public static void length() {
        B b = new B("", 7, 8);
        //@ check b.k == 2; // OK
        //@ check false; // ERROR
    }
    public static void pre() {
        B b = new B("", 7, 8, 9); // ERROR
    }
    public static void one() {
        W w = new W(4);
        //@ check w.r.length == 1 && w.r[0] == 4; // OK
        //@ check false; // ERROR
    }
    public static void none() {
        W w = new W();
        //@ check w.r.length == 0; // OK
        //@ check false; // ERROR
    }
    public static void array(int[] x) {
        W w = new W(x);
        //@ check w.r == x; // OK
        //@ check false; // ERROR
    }
    public static void rec() {
        R r = new R(1, 2);
        //@ check r.a.length == 2; // OK
        //@ check false; // ERROR
    }
    public static void anonymous() {
        W w = new W(4, 5) { };
        //@ check w.r.length == 2 && w.r[1] == 5; // OK
        W e = new W() { };
        //@ check e.r.length == 0; // OK
        //@ check false; // ERROR
    }
    public static void anonymousPre() {
        B b = new B("", 7, 8, 9) { }; // ERROR
    }
    public static void qualified(TestJava t) {
        I i = t.new I(1, 2);
        //@ check i.k == 2; // OK
        I j = t.new I(1, 2, 3) { };
        //@ check j.k == 3; // OK
        //@ check false; // ERROR
    }

    public static class A {
        public int k;
        //@ requires a.length > 0;
        //@ ensures k == a[0];
        //@ pure
        public A(int... a) { k = a[0]; }
    }
    public static void nonEmpty() {
        A a = new A(4);
        //@ check a.k == 4; // OK
        A b = new A(5, 6);
        //@ check b.k == 5; // OK
        //@ check false; // ERROR
    }
    public static void empty() {
        A a = new A(); // ERROR
    }
}
