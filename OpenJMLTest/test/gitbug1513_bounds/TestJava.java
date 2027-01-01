// Issue #1513: assignable t.*, where the type of t is a type variable, denotes the fields of the variable's bound
class Z { public int z; }
class A extends Z { public int x; }
interface I { }
class AI extends A implements I { }

class Unbounded<T> {
    //@ public normal_behavior
    //@   assignable t.*;
    public void set(T t) { }

    public static void client(Unbounded<Object> u, Object o) {
        u.set(o);
    }
}

public class TestJava<T extends A> {
    //@ public normal_behavior
    //@   assignable t.*;
    public void set(T t) { t.x = 1; t.z = 2; }

    //@ public normal_behavior
    //@   assignable t.*;
    public void setOther(T t, T s) { s.x = 1; } // ERROR: s may not be t

    //@ requires a != b;
    public static void havoc(TestJava<A> u, A a, A b) {
        int x = a.x, z = a.z, bx = b.x;
        u.set(a);
        //@ check b.x == bx;
        //@ check a.x == x; // ERROR
        //@ check a.z == z; // ERROR
    }

    //@ assignable a.*;
    public static void frameOK(TestJava<A> u, A a) {
        u.set(a);
    }

    //@ assignable \nothing;
    public static void frameBad(TestJava<A> u, A a) {
        u.set(a); // ERROR
    }
}

// A type variable bounded by another, and one with several bounds
class Nested<T extends A, U extends T> {
    //@ public normal_behavior
    //@   assignable u.*;
    public void setU(U u) { u.x = 1; u.z = 2; }

    //@ public normal_behavior
    //@   assignable v.*;
    public static <V extends A & I> void setV(V v) { v.x = 1; v.z = 2; }

    //@ assignable a.*, b.*;
    public static void frameOK(Nested<A,A> n, A a, AI b) {
        n.setU(a);
        setV(b);
    }

    public static void havoc(Nested<A,A> n, A a, AI b) {
        int x = a.x, y = b.x;
        n.setU(a);
        //@ check a.x == x; // ERROR
        y = b.x;
        setV(b);
        //@ check b.x == y; // ERROR
    }
}
