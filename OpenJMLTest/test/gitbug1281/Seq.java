// Specs of two pure (not spec_pure) methods that call each other: ESC must not unfold them without end (#1281).
// The specs are ill-defined on purpose (pastEnd's spec calls pos(), which requires !pastEnd()), as in sfbug402a.
public class Seq {
    public int p;
    public int len;

    //@ requires !pastEnd();
    //@ ensures \result == p; signals_only \nothing;
    public /*@ pure @*/ Integer pos() { return p; }

    //@ ensures \result != null;
    //@ ensures \result == (pos() > len); signals_only \nothing;
    public /*@ pure @*/ Boolean pastEnd() { return p > len; }

    public void m() {
        //@ assume p <= len;
        //@ assert !pastEnd();
    }
}
