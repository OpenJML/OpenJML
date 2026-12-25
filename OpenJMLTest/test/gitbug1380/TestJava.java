// #1380: a call in a specification must not throw, so in ESC only the spec cases that promise normal
// termination (normal_behavior, or signals_only \nothing) describe it: they give the pure method's axioms
// and its well-definedness. Other cases (behavior with signals, lightweight without signals_only \nothing)
// still describe calls in Java code.
import java.math.BigDecimal;

class Q {
    public int n;

    // A behavior case does not describe calls in specifications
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

    // A lightweight case with signals_only \nothing describes calls in specifications
    //@ requires n >= 0;
    //@ ensures \result == n;
    //@ signals_only \nothing;
    //@ spec_pure
    public int get3() { return n; }

    // A lightweight case without signals_only \nothing may throw a RuntimeException
    //@ requires n >= 0;
    //@ ensures \result == n;
    //@ spec_pure
    public int get4() { return n; }
}

interface I {
    //@ public behavior
    //@   ensures \result >= 0;
    //@   signals_only IllegalArgumentException;
    //@   signals (IllegalArgumentException) k < 0;
    //@ pure
    int f(int k);
}

// The override promises normal termination, so its calls are defined
class C implements I {
    //@ also public normal_behavior
    //@   ensures \result == 0;
    //@ pure
    public int f(int k) { return 0; }
}

public class TestJava {
    //@ requires b.n == 5;
    static void behavior(Q b) {
        //@ check b.get() == 5;   // undefined: get's only case is behavior
    }

    //@ requires a.n == -1 & b.n == 5;
    static void split(Q a, Q b) {
        //@ check b.get2() == 5;
        //@ check false;   // reported: the axiom is not assumed for a, so nothing is infeasible
    }

    //@ requires a.n == -1;
    static void splitUndefined(Q a) {
        //@ check a.get2() >= 0;   // undefined: the call throws
    }

    //@ requires a.n == -1 & b.n == 5;
    static void javaCall(Q a, Q b) {
        int k = b.get();
        //@ check k == 5;
        //@ check false;   // reported
    }

    //@ requires b.n == 5;
    static void lightweightNothing(Q b) {
        //@ check b.get3() == 5;
        //@ check false;   // reported
    }

    //@ requires b.n == 5;
    static void lightweight(Q b) {
        //@ check b.get4() == 5;   // undefined: the case may throw
    }

    static void alsoNormal(C c) {
        //@ check c.f(-1) == 0;   // defined: C's case terminates normally
    }

    static void alsoThrows(I i) {
        //@ check i.f(1) >= 0;   // undefined: I's only case is behavior
    }

    static void bigDecimal() {
        BigDecimal b = BigDecimal.valueOf(300, 1);
        //@ check b.intValueExact() == 30;
        //@ check false;   // reported
    }
}
