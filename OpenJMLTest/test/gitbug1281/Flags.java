// Well-defined specs of two pure (not spec_pure) methods that call each other: ESC ends and still verifies (#1281)
public class Flags {
    public int p;
    public int len;

    //@ ensures \result == (p > len);
    //@ ensures \result == !notPast(); signals_only \nothing;
    public /*@ pure @*/ Boolean past() { return p > len; }

    //@ ensures \result == (p <= len);
    //@ ensures \result == !past(); signals_only \nothing;
    public /*@ pure @*/ Boolean notPast() { return p <= len; }

    public void m() {
        //@ assume p > len;
        //@ assert past();
        //@ assert !notPast();
    }
}
