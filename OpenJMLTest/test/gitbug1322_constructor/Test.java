// The object that an enum constructor initializes is new, as in a class (#1322): no errors in K or E
public class Test {
    static class K {
        final int v; int w;
        //@ requires v >= 0;
        //@ ensures this.v == v;
        //@ pure
        K(int v) { this.v = v; this.w = v; }
    }

    enum E {
        A(1), B(2);
        final int v; int w;
        static int count = 0;
        //@ requires v >= 0;
        //@ ensures this.v == v;
        //@ pure
        E(int v) { this.v = v; this.w = v; }
        //@ requires count < 100;
        //@ assignable \nothing;
        void m() { count++; }               // error: not in the frame
    }
}
