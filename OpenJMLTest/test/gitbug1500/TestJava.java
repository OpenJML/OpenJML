// RAC of an anonymous class created with a qualifier: p.new A(...) {...} (#1500)
public class TestJava {
    public int id;
    public TestJava(int id) { this.id = id; }

    public class A {
        public int k;
        public A() { k = 0; }
        //@ requires i > 0;
        //@ ensures k == i;
        public A(int i) { k = i; }
        public A(TestJava t) { k = t.id; }
        public A(int i, Object o) { k = i; }
        public int outer() { return id; }
    }

    public static TestJava make(int i) {
        System.out.println("make " + i);
        return new TestJava(i);
    }
    public static int arg(int i) {
        System.out.println("arg " + i);
        return i;
    }
    public static void print(String s, A a) {
        System.out.println(s + " " + a.k + " " + a.outer());
    }

    public static void noArgs(TestJava p) {
        print("noArgs", p.new A() { });
    }
    public static void args(TestJava p) {
        print("args", p.new A(5) { });
    }
    // an argument of the same type as the qualifier
    public static void sameType(TestJava p, TestJava q) {
        print("sameType", p.new A(q) { });
    }
    // the qualifier and the argument are evaluated once, in order
    public static void order() {
        print("order", make(3).new A(arg(6)) { });
    }
    // the anonymous class has its own enclosing instance, which is not the qualifier
    public void instance(TestJava p) {
        print("instance", p.new A(7) {
            public int outer() { return 1000 * super.outer() + id; }
        });
    }
    public static void named(TestJava p) {
        print("named", p.new A(8));
    }
    public static void wrong_pre(TestJava p) {
        print("wrong_pre", p.new A(-5) { }); // ERROR
    }
    public static void wrong_nullArg(TestJava p) {
        print("wrong_nullArg", p.new A(9, null) { }); // ERROR
    }
    public static void nullQualifier(/*@ nullable */ TestJava p) {
        try {
            p.new A(5) { };
            System.out.println("no exception");
        } catch (NullPointerException e) {
            System.out.println("nullQualifier");
        }
    }

    public static void main(String... args) {
        TestJava p = new TestJava(1);
        TestJava q = new TestJava(2);
        noArgs(p);
        args(p);
        sameType(p, q);
        order();
        q.instance(p);
        named(p);
        wrong_pre(p);
        wrong_nullArg(p);
        nullQualifier(null);
    }
}
