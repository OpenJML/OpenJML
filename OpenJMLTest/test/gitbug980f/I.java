// Issue #980 / #896: as gitbug980c, but the precondition n != 0 makes 10 / n well-defined, so neither the
// bodiless I.m nor the implementing S.m reports anything.
public interface I {
    //@ requires n != 0;
    //@ ensures \result == 10 / n;
    //@ pure
    public int m(int n);
}
