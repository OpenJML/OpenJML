// Issue #1162: the invariant calls a pure non-helper method of its own class, so the invariant is
// recursive. The recursive occurrence is skipped in that one translation, but pos() must not become
// helper: the call of c.pos() in E.h, made while c's invariant is false, must still fail.
public class C {
    public int f;

    //@ public invariant pos();

    //@ ensures \result == (f > 0);
    public /*@ pure */ boolean pos() { return f > 0; }

    //@ requires x > 0;
    public C(int x) { f = x; }
}

class E {
    public void h(C c) {
        c.f = 0;
        boolean b = c.pos(); // ERROR: c's invariant does not hold at the call
        c.f = 1;
    }
}
