// A String literal is not fresh (#1392): it is interned when its class is loaded, before the pre-state of any
// method, so a spec_pure method may return one. A new String is fresh, and is reported.
public class L {
    //@ spec_pure
    static String lit() { return "lit"; } // verifies

    //@ spec_pure
    static String fresh() { return new String("x"); } // ERROR: PossiblyFreshReturn

    //@ requires s != null;
    static void m(String s) {
        String t = "lit";
        //@ check !\fresh(t); // verifies
        //@ check t != s; // ERROR: s may be the interned literal
    }
}
