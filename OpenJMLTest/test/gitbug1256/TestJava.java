// A code spec case describes only the declaring class's implementation, so a caller may use it only when the
// receiver's dynamic type is exactly that class
public class TestJava {
    static class Base {
        //@ public code normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int m() { return 1; }
    }

    static class Sub extends Base {
        @Override
        public int m() { return 2; }
    }

    public static void viaBase() {
        Base b = new Sub();
        int r = b.m();
        //@ check r == 1; // ERROR: b is a Sub, whose m returns 2
    }

    public static void exactBase() {
        Base b = new Base();
        int r = b.m();
        //@ check r == 1; // verifies: the dynamic type is exactly Base
    }
}
