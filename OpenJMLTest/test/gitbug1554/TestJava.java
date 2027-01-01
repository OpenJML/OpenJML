// A boxed boolean is Boolean.TRUE or Boolean.FALSE. Only the checks marked ERROR are to be reported.
public class TestJava {
    Boolean fld = false;

    static void constant() {
        Boolean t = true, f = false;
        //@ check t == Boolean.TRUE & f == Boolean.FALSE & t != f;
        //@ check t & !f;
    }
    static void variable(boolean b, boolean c) {
        Boolean t = b, u = c;
        //@ check t == (b ? Boolean.TRUE : Boolean.FALSE);
        //@ check (t == u) == (b == c);
        //@ check t == Boolean.valueOf(b);
    }
    static void toObject(boolean b) {
        Object o = b;
        //@ check b ==> o == Boolean.TRUE;
        //@ check o instanceof Boolean;
    }
    void assigned(boolean b) {
        fld = !b;
        Boolean[] a = { b };
        //@ check b ==> fld == Boolean.FALSE & a[0] == Boolean.TRUE;
    }
    //@ ensures \result == (i > 0 ? Boolean.TRUE : Boolean.FALSE);
    static Boolean returned(int i) { return i > 0; }

    //@ ensures \result == o;
    //@ spec_pure
    static Object id(Object o) { return o; }

    static void inSpec() {
        //@ check id(true) == Boolean.TRUE;
    }
    @SuppressWarnings("removal")
    static void constructed() {
        Boolean n = new Boolean(true);
        Boolean t = true;
        //@ check n.equals(t);
        //@ check n != t;
    }
    static void wrong1() {
        Boolean t = true;
        //@ check t != Boolean.TRUE; // ERROR
    }
    static void wrong2(boolean b) {
        Boolean t = b;
        //@ check t == Boolean.TRUE; // ERROR
    }
    static void wrong3(Boolean p) {
        Boolean t = p.booleanValue();
        //@ check t == p; // ERROR: p may be another object
    }
}
