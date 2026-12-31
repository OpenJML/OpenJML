// The initializers of an anonymous class run after the superclass constructor, whose postconditions may then not hold (#1239)
public class TestJava {
    static class A {
        public int k;
        //@ ensures k == x;
        //@ signals_only \nothing;
        //@ pure
        public A(int x) { k = x; }
    }
    static int g;

    static void throwing() {
        try {
            A a = new A(5) { { if (true) throw new IllegalStateException(); } };
        } catch (IllegalStateException e) {
            //@ check false; // ERROR
        }
    }
    static void assigns() {
        A a = new A(5) { { k++; } };
        //@ check a.k == 6; // OK
        //@ check a.k == 5; // ERROR
    }
    static void assignsStatic() {
        g = 0;
        A a = new A(5) { { g = 1; } };
        //@ check a.k == 5; // OK
        //@ check g == 0; // ERROR
    }
    static void field() {
        A a = new A(5) { int z = 7; };
        //@ check a.k == 5; // OK
        //@ check false; // ERROR
    }
}
