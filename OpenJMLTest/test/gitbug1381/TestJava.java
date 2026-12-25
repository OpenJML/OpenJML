// #1381: a pure method keeps its value along every path to a join on which nothing it reads is written, also
// when an earlier heap is reached by several paths.
public class TestJava {

    //@ requires a.end() < 1000;
    static void afterTry(A a) {
        int e = a.end();
        int g = a.get();
        try { a.set(e + 1); } catch (IllegalArgumentException x) {}
        //@ check a.get() == g;
    }

    //@ requires a.end() < 1000;
    static void inCatch(A a) {
        int e = a.end();
        int g = a.get();
        try { a.set(e + 1); /*@ unreachable; */ } catch (IllegalArgumentException x) {
            //@ check a.get() == g;
        }
    }

    static void afterTryUnknown(A a, int p) {
        int g = a.get();
        try { a.set(p); } catch (IllegalArgumentException x) {}
        //@ check a.get() == g || a.get() == p;
        //@ check a.get() == g; // ERROR: set may succeed
    }

    //@ requires a.end() < 1000;
    static void nestedTry(A a) {
        int e = a.end();
        int g = a.get();
        try {
            try { a.set(e + 1); } catch (IllegalStateException x) {}
        } catch (IllegalArgumentException x) {}
        //@ check a.get() == g;
    }
}

abstract class A {
    //@ public normal_behavior
    //@ pure
    public abstract int end();

    //@ public normal_behavior
    //@ pure
    public abstract int get();

    //@ public normal_behavior
    //@   requires p <= end();
    //@   assignable objectState;
    //@   ensures end() == \old(end());
    //@   ensures get() == p;
    //@ also public exceptional_behavior
    //@   requires p > end();
    //@   assignable \nothing;
    //@   signals_only IllegalArgumentException;
    public abstract void set(int p);
}

class D {
    public int f, g, h;

    //@ public normal_behavior
    //@   reads f;
    //@ pure
    public native int get();

    //@ public normal_behavior
    //@   assignable f;
    //@   ensures get() == k;
    public native void set(int k);

    // The write to h precedes the if, so its heap is reached through both branches
    void diamond(boolean b) {
        int v = get();
        h = 1;
        if (b) g = 1; else g = 2;
        //@ check get() == v;
    }

    void diamondWrong(boolean b) {
        int v = get();
        h = 1;
        if (b) g = 1; else f = 2;
        //@ check b ==> get() == v;
        //@ check get() == v; // ERROR: the else branch writes f
    }

    void beforeDiamondWrong(boolean b) {
        int v = get();
        f = 1;
        if (b) g = 1; else g = 2;
        //@ check get() == v; // ERROR: f is written before the if
    }

    void twoDiamonds(boolean b, boolean c) {
        int v = get();
        if (b) g = 1; else g = 2;
        if (c) h = 1; else h = 2;
        //@ check get() == v;
    }

    // Each branch leaves its own value: no path may be linked to the other one's
    void branches(boolean b, boolean c) {
        if (b) set(3); else set(5);
        if (c) g = 1; else h = 2;
        //@ check get() == (b ? 3 : 5);
        //@ check get() == 3; // ERROR
    }

    // 2^12 paths, but each earlier heap is visited once
    void manyDiamonds(boolean b) {
        int v = get();
        if (b) g = 1; else h = 1;
        if (b) g = 2; else h = 2;
        if (b) g = 3; else h = 3;
        if (b) g = 4; else h = 4;
        if (b) g = 5; else h = 5;
        if (b) g = 6; else h = 6;
        if (b) g = 7; else h = 7;
        if (b) g = 8; else h = 8;
        if (b) g = 9; else h = 9;
        if (b) g = 10; else h = 10;
        if (b) g = 11; else h = 11;
        if (b) g = 12; else h = 12;
        //@ check get() == v;
    }

    // A pure constructor changes no pre-existing object, whatever the callee reads
    void allocations(A a, boolean b) {
        int v = a.get();
        P p = new P();
        if (b) p = new P(); else p = new P();
        //@ check a.get() == v;
    }
}

class P {
    //@ public normal_behavior
    //@ pure
    public P() {}
}
