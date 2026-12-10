// A null argument to a String parameter of a model method, in a spec translated more than once (#1242)
public class NullStr {

    //@ public normal_behavior
    //@   ensures \result == (s == null);
    //@ public spec_pure helper model boolean isNull(nullable String s);

    //@ public normal_behavior
    //@   ensures \result == (s == null);
    //@ public spec_pure model boolean isNullNH(nullable String s);

    //@ public normal_behavior
    //@   ensures isNull(null);
    //@   ensures isNullNH(null);
    //@ pure
    public NullStr() {}

    public static void m() {
        NullStr n = new NullStr();
        //@ assert n.isNull(null) && n.isNullNH(null);
        //@ assert !n.isNull("");
    }

    public static void k() {
        NullStr n = new NullStr();
        //@ assert n.isNull(""); // fails
    }
}
