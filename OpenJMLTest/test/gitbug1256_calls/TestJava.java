// Which calls may use a code spec case: those that certainly run the declaring class's body, and those whose receiver's
// dynamic class is exactly the declaring class (#1256, #1243)
public class TestJava {
    public static int g;

    static class Base {
        //@ public code normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int m() { return 1; }

        //@ public code normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public final int fin() { return 1; }

        //@ public normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int self() { return m(); } // ERROR: an override of m might run

        //@ public code normal_behavior
        //@   assignable \nothing;
        public void frame() { }
    }

    static class Sub extends Base {
        @Override public int m() { return 2; }

        //@ public normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int sup() { return super.m(); } // verifies

        @Override public void frame() { g = 5; }
    }

    static final class Fin extends Base { }

    static class Gen<T> {
        //@ public code normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int m() { return 1; }
    }

    // A code case with a precondition, as the only case: a call that might run an override has no precondition
    static class Pre {
        //@ public code normal_behavior
        //@   requires i > 0;
        //@   ensures \result == i;
        //@ pure
        public int m(int i) { return i; }
    }

    static final class FinPre extends Pre { }

    // An inherited (not code) case beside a code case
    static class Both {
        //@ public normal_behavior
        //@   ensures \result > 0;
        //@ also public code normal_behavior
        //@   ensures \result == 1;
        //@ pure
        public int m() { return 1; }
    }

    public static void unknown(Base b) {
        int r = b.m();
        //@ check r == 1; // ERROR
    }

    public static void inSpec(Base b) {
        //@ check b.m() == 1; // ERROR
    }

    public static void exact() {
        Base b = new Base();
        int r = b.m();
        //@ check r == 1; // verifies
        //@ check b.m() == 1; // verifies
    }

    public static void finalMethod(Base b) {
        int r = b.fin();
        //@ check r == 1; // verifies
    }

    public static void finalClass(Fin b) {
        int r = b.m();
        //@ check r == 1; // verifies
    }

    public static void generic(Gen<String> b) {
        int r = b.m();
        //@ check r == 1; // ERROR
    }

    public static void genericExact() {
        Gen<String> b = new Gen<>();
        int r = b.m();
        //@ check r == 1; // verifies
    }

    public static void preUnknown(Pre b) {
        int r = b.m(1);
        //@ check r == 1; // ERROR
    }

    public static void preExact() {
        Pre b = new Pre();
        int r = b.m(0); // ERROR: precondition
    }

    public static void preFinal(FinPre b) {
        int r = b.m(0); // ERROR: precondition
    }

    public static void both(Both b) {
        int r = b.m();
        //@ check r > 0; // verifies
        //@ check r == 1; // ERROR
    }

    //@ requires g == 0;
    public static void frameUnknown(Base b) {
        b.frame();
        //@ check g == 0; // ERROR
    }

    //@ requires g == 0;
    public static void frameExact() {
        Base b = new Base();
        b.frame();
        //@ check g == 0; // verifies
    }

    //@ requires g == 0;
    public static void frameOverride(Sub b) {
        b.frame(); // does not inherit the code case, so it has the default frame
        //@ check g == 0; // ERROR
    }
}
