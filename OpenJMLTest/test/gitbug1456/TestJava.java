// After new Sub(s), where Sub's constructor calls s.super(), s is the enclosing instance of the superclass (#1456)
public class TestJava extends T {
    class Sub extends T.Inner {
        Sub(T s) { s.super(); }
        // through this(...), with the formals in another order
        Sub(int k, T s) { this(s); }
        // the qualifier is not a formal
        //@ requires a.length > 0 && a[0] != null;
        Sub(T s, T[] a) { a[0].super(); }
        // the formal is assigned before it is passed on
        Sub(T s, T t, int k) { this((s = t) == null ? 0 : 1, s); }
    }
    // the superclass of the superclass
    class Sub2 extends Sub {
        Sub2(T x, T y) { super(y); }
    }

    //@ requires s != this;
    public void create(T s) {
        Sub i = new Sub(s);
        //@ assume v == 0;
        i.set();
        //@ check s.v == 1; // OK
        //@ check v == 0; // OK
        //@ check false; // ERROR
    }
    public void viaThis(T s) {
        Sub i = new Sub(3, s);
        i.set();
        //@ check s.v == 1; // OK
        //@ check false; // ERROR
    }
    //@ requires x != y;
    public void twoLevels(T x, T y) {
        Sub2 i = new Sub2(x, y);
        //@ assume x.v == 0;
        i.set();
        //@ check y.v == 1; // OK
        //@ check x.v == 0; // OK
        //@ check false; // ERROR
    }
    public void topLevel(T s) {
        Top i = new Top(s);
        i.set();
        //@ check s.v == 1; // OK
        //@ check false; // ERROR
    }
    public void asInner(T s) {
        T.Inner i = new Sub(s);
        i.set();
        //@ check s.v == 1; // OK
        //@ check false; // ERROR
    }
    // a class and its superclass in the same outer class
    public static void sameOuter(T s, T t) {
        T.InnerSub i = t.new InnerSub(s);
        //@ assume s != t && t.v == 0;
        i.set();
        //@ check s.v == 1; // OK
        //@ check t.v == 0; // OK
        //@ check false; // ERROR
    }
    //@ requires a.length > 0 && a[0] != null;
    public void notFormal(T s, T[] a) {
        Sub i = new Sub(s, a);
        i.set();
        //@ check s.v == 1; // ERROR
    }
    //@ requires s != t;
    public void assigned(T s, T t) {
        Sub i = new Sub(s, t, 0);
        i.set();
        //@ check s.v == 1; // ERROR
    }
}

class Top extends T.Inner {
    Top(T s) { s.super(); }
}

class T {
    public int v;
    public class Inner {
        //@ assignable v;
        //@ ensures v == 1;
        public void set() { v = 1; }
    }
    public class InnerSub extends Inner {
        public InnerSub(T s) { s.super(); }
    }
}
