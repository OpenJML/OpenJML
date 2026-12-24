// #1290: a String literal's length and characters are known inside quantifier bodies and method axioms.
public class Q {
    public static void q1(String s) {
        //@ assume s != null && s.length() == 1;
        //@ assert (\forall int i; i == 0; ("a" + s).length() == 2);
    }

    public static void q2(String s) {
        //@ assume s != null && s.length() == 1;
        //@ assert (\forall int i; i == 0; (s + s).length() == 2);
    }

    public static void q3(String s) {
        //@ assume s != null && s.length() == 1;
        //@ assert ("a" + s).length() == 2;
    }

    public static void q4() {
        //@ assert (\forall int i; 0 <= i < 3; "abc".charAt(i) != 'x');
    }

    public static void n1(/*@ nullable */ String t, String s) {
        //@ assume t == null && s != null && s.length() == 1;
        //@ assert (t + s).length() == 5;
    }

    public static void n2(/*@ nullable */ String t, String s) {
        //@ assume t == null && s != null && s.length() == 1;
        //@ assert (\forall int i; i == 0; (t + s).length() == 5);
    }

    //@ public normal_behavior
    //@   requires 0 <= k < 100;
    //@   ensures \result == "ab".length() + k;
    public static /*@ pure */ int g(int k) { return 2 + k; }

    public static void a1() {
        //@ assert (\forall int i; 0 <= i < 3; g(i) == i + 2);
    }

    //@ public normal_behavior
    //@   assignable \everything;
    public static void h() {}

    public static void after() {
        h();
        //@ assert "abc".length() == 3 && "abc".charAt(1) == 'b';
        h();
        //@ assert (\forall int i; i == 0; "abc".length() == 3);
    }

    public static void wrong(String s) {
        //@ assume s != null && s.length() == 1;
        //@ assert (\forall int i; i == 0; ("a" + s).length() == 3); // ERROR
    }
}
