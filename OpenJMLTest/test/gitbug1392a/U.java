// A pure (not spec_pure) method with a reference result is not usable in specifications (#1392): a call
// to it there is warned about, and since its default signals_only is not \nothing, the call is undefined
// (#1380). With an explicit signals_only \nothing the call is defined. A primitive result is grandfathered (#1393).
public class U {
    //@ pure
    static Object e(Object o) { return o; }

    //@ signals_only \nothing; pure
    static Object en(Object o) { return o; }

    //@ pure
    static int p(int i) { return i; }

    //@ ensures e(this) != null; // ERROR: undefined
    void m1() { }

    //@ ensures en(this) != null; // defined, and verifies: the result is non-null by default; the call is still warned about
    void m2() { }

    //@ ensures p(1) == 1; // no warning, defined; not provable (p has no ensures)
    void m3() { }
}
