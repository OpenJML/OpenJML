// Each argument of p.new A(...) {...} is checked against the nullness of its own formal parameter (#1500)
public class TestJava {
    public class A {
        //@ pure
        public A(Object o) { }
        //@ pure
        public A(Object o, /*@ nullable */ Object r) { }
        //@ pure
        public A(/*@ nullable */ Object o, int i, Object r) { }
    }
    public static void one(TestJava p, Object o) {
        A a = p.new A(o) { }; // OK
    }
    public static void wrong_one(TestJava p) {
        A a = p.new A(null) { }; // ERROR
    }
    public static void nullable(TestJava p, Object o) {
        A a = p.new A(o, null) { }; // OK
    }
    public static void wrong_first(TestJava p) {
        A a = p.new A(null, null) { }; // ERROR
    }
    public static void nullableFirst(TestJava p, Object o) {
        A a = p.new A(null, 1, o) { }; // OK
    }
    public static void wrong_last(TestJava p, Object o) {
        A a = p.new A(o, 1, null) { }; // ERROR
    }
}
