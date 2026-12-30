// An anonymous class created with a qualifier: p.new A() {...} (#1455)
public class TestJava {
    public int v;
    public class A {
        public int k;
        //@ assignable v;
        //@ ensures v == 1;
        public void one() { v = 1; }

        //@ ensures k == 0;
        //@ pure
        public A() { k = 0; }
        //@ requires i > 0;
        //@ ensures k == i;
        //@ pure
        public A(int i) { k = i; }
    }
    //@ requires q != p;
    public static void unqualifiedArgs(TestJava p, TestJava q) {
        A a = p.new A() { };
        //@ assume q.v == 0;
        a.one();
        //@ check p.v == 1; // OK
        //@ check q.v == 0; // OK
        //@ check false; // ERROR
    }
    public static void args(TestJava p) {
        A a = p.new A(5) { };
        a.one();
        //@ check p.v == 1; // OK
        //@ check false; // ERROR
    }
    public static void pre(TestJava p) {
        A a = p.new A(0) { }; // ERROR
    }
    //@ requires p != this;
    public void instance(TestJava p) {
        A a = p.new A() {
            public void one() { v = 1; } // ERROR - TestJava.this.v, not p.v
        };
        //@ assume v == 0;
        a.one();
        //@ check p.v == 1; // OK
        //@ check v == 0; // OK
        //@ check false; // ERROR
    }
    public static void nullQualifier(/*@ nullable */ TestJava p) {
        A a = p.new A() { }; // ERROR
    }
    // without a qualifier
    public void unqualified() {
        A a = new A(5) { };
        a.one();
        //@ check v == 1; // OK
        //@ check false; // ERROR
    }
    public void unqualifiedPre() {
        A a = new A(0) { }; // ERROR
    }
    // not anonymous
    public static void named(TestJava p) {
        A a = p.new A(3);
        a.one();
        //@ check a.k == 3 && p.v == 1; // OK
        //@ check false; // ERROR
    }
}
