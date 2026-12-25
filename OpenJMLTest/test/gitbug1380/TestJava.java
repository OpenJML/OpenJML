// #1380: the axiom of a pure method whose spec case may throw (a signals clause) holds only
// where the call terminates normally; a call in a spec where it may throw is undefined
import java.math.BigDecimal;

class Q {
    public int n;
    //@ public behavior
    //@   ensures \result == n & n >= 0;
    //@   signals_only IllegalStateException;
    //@   signals (IllegalStateException) n < 0;
    //@ spec_pure
    public int get() { if (n < 0) throw new IllegalStateException(); return n; }

    //@ public normal_behavior
    //@   requires n >= 0;
    //@   ensures \result == n & n >= 0;
    //@ also public exceptional_behavior
    //@   requires n < 0;
    //@   signals_only IllegalStateException;
    //@ spec_pure
    public int get2() { if (n < 0) throw new IllegalStateException(); return n; }

    // IllegalStateException is listed but no signals clause covers it: it may be thrown whenever
    //@ public behavior
    //@   ensures \result == n & n >= 0;
    //@   signals_only IllegalStateException;
    //@ spec_pure
    public int get3() { if (n < 0) throw new IllegalStateException(); return n; }
}

interface I {
    //@ public behavior
    //@   ensures \result >= 0;
    //@   signals_only IllegalArgumentException;
    //@   signals (IllegalArgumentException) k < 0;
    //@ pure
    int f(int k);
}

// The override promises normal termination, so its calls are defined even where I's case may throw
class C implements I {
    //@ also public normal_behavior
    //@   ensures \result == 0;
    //@ pure
    public int f(int k) { return 0; }
}

public class TestJava {
    //@ requires a.n == -1 & b.n == 5;
    static void behavior(Q a, Q b) {
        //@ check b.get() == 5;
        //@ check false;   // reported
    }

    //@ requires a.n == 1 & b.n == 5;
    static void bothOK(Q a, Q b) {
        //@ check b.get() == 5;
        //@ check false;   // reported
    }

    //@ requires a.n == -1 & b.n == 5;
    static void split(Q a, Q b) {
        //@ check b.get2() == 5;
        //@ check false;   // reported
    }

    //@ requires a.n == -1 & b.n == 5;
    static void javaCall(Q a, Q b) {
        int k = b.get();
        //@ check false;   // reported
    }

    //@ requires a.n == -1;
    static void undefined(Q a) {
        //@ check a.get() >= 0;   // undefined: the call throws
    }

    //@ requires a.n == -1 & b.n == 5;
    static void uncoveredAxiom(Q a, Q b) {
        int k = b.get3();
        //@ check false;   // reported
    }

    //@ requires b.n == 5;
    static void uncovered(Q b) {
        //@ check b.get3() == 5;   // undefined: the call may throw
    }

    static void alsoNormal(C c) {
        //@ check c.f(-1) == 0;   // defined: C's case terminates normally
    }

    static void alsoThrows(I i) {
        //@ check i.f(1) >= 0;
        //@ check i.f(-1) >= 0;   // undefined: I's case may throw
    }

    static void bigDecimal() {
        BigDecimal a = BigDecimal.valueOf(-275, 2);
        BigDecimal b = BigDecimal.valueOf(300, 1);
        //@ check b.intValueExact() == 30;
        //@ check false;   // reported
    }
}
