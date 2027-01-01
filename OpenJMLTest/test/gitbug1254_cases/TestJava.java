// A call writes only what every spec case whose precondition holds allows, so a value survives the call if the writes
// of one such case miss its reads clause (#1254)
public class TestJava {
    public int x, y;

    //@ public normal_behavior
    //@   reads x;
    //@ spec_pure
    public int g() { return x; }

    //@ public normal_behavior
    //@   reads \everything;
    //@ spec_pure
    public int h() { return y; }

    //@ public normal_behavior
    //@   assignable x, y;
    //@ also public normal_behavior
    //@   requires n == 0;
    //@   assignable y;
    //@ also public normal_behavior
    //@   requires n < 0;
    //@   assignable \nothing;
    public void m(int n) { if (n > 0) x = n; if (n >= 0) y = n; }

    static void other(TestJava a) {
        int r = a.g();
        a.m(0);
        //@ check r == a.g();
    }

    static void nothing(TestJava a) {
        int r = a.h();
        a.m(-1);
        //@ check r == a.h();
    }

    static void wrong_other(TestJava a) {
        int r = a.h();
        a.m(0);
        //@ check r == a.h(); // ERROR
    }

    // The precondition of the restricting case does not hold
    static void wrong_case(TestJava a) {
        int r = a.g();
        a.m(1);
        //@ check r == a.g(); // ERROR
    }

    static void wrong_unknown(TestJava a, int n) {
        int r = a.g();
        a.m(n);
        //@ check r == a.g(); // ERROR
    }

    static void nonpositive(TestJava a, int n) {
        int r = a.g();
        a.m(n);
        //@ check n <= 0 ==> r == a.g();
    }
}
