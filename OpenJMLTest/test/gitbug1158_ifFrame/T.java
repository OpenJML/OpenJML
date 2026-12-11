// A spec_pure method keeps its value across an 'if' in which only one branch changes the heap, and across
// allocations that are not the last heap step before the call (#1158)
final class D {
    public final int v;
    public int u;

    //@ public normal_behavior
    //@   ensures this.v == v;
    //@ pure
    public D(int v) { this.v = v; }

    //@ public normal_behavior
    //@   reads this.v;
    //@ spec_pure helper
    public int code() { return v; }

    // No reads clause: \everything
    //@ public normal_behavior
    //@ spec_pure helper
    public int codeAny() { return v; }

    //@ public normal_behavior
    //@   reads this.u;
    //@ spec_pure helper
    public int codeU() { return u; }
}

class E { public int w; }

public class T {
    //@ requires d.code() == 7;
    public static void thenWrite(D d, E e, boolean b) {
        if (b) e.w = 1;
        //@ assert d.code() == 7;
    }

    //@ requires d.code() == 7;
    public static void elseWrite(D d, E e, boolean b) {
        if (b) {} else e.w = 1;
        //@ assert d.code() == 7;
    }

    //@ requires d.code() == 7;
    public static void bothWrite(D d, E e, boolean b) {
        if (b) e.w = 1; else e.w = 2;
        //@ assert d.code() == 7;
    }

    //@ requires d.code() == 7;
    public static void thenAlloc(D d, boolean b) {
        /*@ nullable */ Object o = null;
        if (b) o = new Object();
        //@ assert d.code() == 7;
    }

    //@ requires d.codeAny() == 7;
    public static void thenAllocAny(D d, boolean b) {
        /*@ nullable */ Object o = null;
        if (b) o = new Object();
        //@ assert d.codeAny() == 7;
    }

    //@ requires d.code() == 7;
    public static void allocThenWrite(D d, E e) {
        Object o = new Object();
        e.w = 1;
        //@ assert d.code() == 7;
    }

    //@ requires d.code() == 7;
    public static void throwingBranch(D d, /*@ nullable */ E e) {
        if (e == null) throw new RuntimeException();
        //@ assert d.code() == 7;
    }

    // Negative: the write may change what codeU reads
    //@ requires d.codeU() == 7;
    public static void thenWriteRead(D d, boolean b) {
        if (b) d.u = 3;
        //@ assert d.codeU() == 7;  // ERROR
    }

    // Negative: as above, write in the else branch
    //@ requires d.codeU() == 7;
    public static void elseWriteRead(D d, boolean b) {
        if (b) {} else d.u = 3;
        //@ assert d.codeU() == 7;  // ERROR
    }

    // Negative: codeAny reads \everything
    //@ requires d.codeAny() == 7;
    public static void thenWriteAny(D d, E e, boolean b) {
        if (b) e.w = 1;
        //@ assert d.codeAny() == 7;  // ERROR
    }
}
