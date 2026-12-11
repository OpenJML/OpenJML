// A pure method's axioms with several spec cases, under an invariant that calls a method (#1107)
public final class M {
    private /*@ spec_public */ final int p;

    //@ public invariant getP() >= 0;

    //@ requires q >= 0;
    //@ ensures getP() == q;
    //@ pure
    public M(int q) { p = q; }

    //@ ensures \result == p;
    //@ pure helper
    public int getP() { return p; }

    // Inherits Object's spec cases
    //@ also ensures \result == (x instanceof M && ((M)x).getP() == getP());
    //@ pure
    public boolean equals(/*@ nullable */ Object x) { return x instanceof M m && m.p == p; }

    //@ requires x == null;
    //@ ensures !\result;
    //@ also
    //@ requires x != null;
    //@ ensures \result == (x instanceof M && ((M)x).getP() == getP());
    //@ pure
    public boolean same(/*@ nullable */ Object x) { return x instanceof M m && m.p == p; }
}

class T {
    public static void test() {
        M a = new M(7);
        M b = new M(7);
        //@ assert a.equals(b);
    }

    public static void test2() {
        M a = new M(7);
        M b = new M(7);
        //@ assert a.same(b);
    }
}
