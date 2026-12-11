// #1276: the method axioms of String.concat (spec '+') must bind its 'old' variables,
// not leave them free (which made every concatenation have the same length).
public class W {
    //@ public normal_behavior
    //@   ensures \result == ("a" + s).length();
    public static /*@ pure */ int f(/*@ non_null */ String s) { return 1 + s.length(); }

    public static void m9(String s, String t) {
        //@ assume s != null && t != null && s.length() == 1 && t.length() == 2;
        //@ assert f(s) == f(t); // ERROR
    }

    public static void m10(String s, String t) {
        //@ assume s != null && t != null && s.length() == 1 && t.length() == 2;
        //@ assert (\forall int i; i == 0; ("a" + s).length() == ("a" + t).length()); // ERROR
    }

    public static void m11(String s, String t) {
        //@ assume s != null && t != null && s.length() == 1 && t.length() == 2;
        //@ assert f(s) + 1 == f(t);
    }
}
