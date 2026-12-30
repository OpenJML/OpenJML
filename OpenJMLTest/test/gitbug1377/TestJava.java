// A constant that is narrowed and then boxed (JLS 5.2) is boxed as the target type: Short s = 42 is a Short, not an
// Integer (#1377). Each wrong_ method must fail: it verified vacuously, or proved a false type, when boxed as an Integer.
public class TestJava {

    static class H {
        /*@ nullable */ Short fld;
    }

    public static void declShort() {
        Short s = 42;
        //@ assert s == 42 && \typeof(s) == \type(Short);
    }

    public static void wrong_declShort() {
        Short s = 42;
        //@ assert false;
    }

    public static void declByte() {
        Byte b = -128;
        //@ assert b == -128 && \typeof(b) == \type(Byte);
    }

    public static void wrong_declByte() {
        Byte b = -128;
        //@ assert false;
    }

    public static void declCharacter() {
        Character c = 97;
        //@ assert c == 'a' && \typeof(c) == \type(Character);
    }

    public static void wrong_declCharacter() {
        Character c = 97;
        //@ assert false;
    }

    public static void charToShort() {
        Short s = 'a';
        //@ assert s == 97 && \typeof(s) == \type(Short);
    }

    public static void wrong_charToShort() {
        Short s = 'a';
        //@ assert false;
    }

    public static void constantVariable() {
        final int q = 42;
        Short s = q;
        //@ assert s == 42;
    }

    public static void wrong_constantVariable() {
        final int q = 42;
        Short s = q;
        //@ assert false;
    }

    public static void switchExpr(int q) {
        Byte b = switch (q) { case 0 -> 1; default -> 2; };
        //@ assert b == (q == 0 ? 1 : 2);
    }

    public static void wrong_switchExpr(int q) {
        Byte b = switch (q) { case 0 -> 1; default -> 2; };
        //@ assert false;
    }

    public static void assign() {
        Short s;
        s = 42;
        //@ assert s == 42 && \typeof(s) == \type(Short);
    }

    public static void wrong_assign() {
        Short s;
        s = 42;
        //@ assert \typeof(s) == \type(Integer);
    }

    //@ requires \nonnullelements(a) && a.length > 0;
    public static void fieldAndArray(H h, Short[] a) {
        h.fld = 42;
        a[0] = 43;
        //@ assert h.fld == 42 && a[0] == 43;
        Short[] b = { 44 };
        //@ assert b[0] == 44;
    }

    //@ requires \nonnullelements(a) && a.length > 0;
    public static void wrong_fieldAndArray(H h, Short[] a) {
        h.fld = 42;
        a[0] = 43;
        Short[] b = { 44 };
        //@ assert false;
    }

    //@ ensures \result == 42;
    public static Short ret() {
        return 42;
    }

    //@ ensures \result == 43;
    public static Short wrong_ret() {
        return 42;
    }

    // Not narrowed: the constant is boxed as its own type
    public static void widened() {
        Object o = 42;
        Number n = 42;
        Comparable<Integer> c = 42;
        Object d = 'a';
        //@ assert \typeof(o) == \type(Integer) && \typeof(n) == \type(Integer);
        //@ assert \typeof(c) == \type(Integer) && \typeof(d) == \type(Character);
    }

    public static void wrong_widened() {
        Object o = 42;
        Number n = 42;
        //@ assert false;
    }

    // The int result of ++ or -- is also narrowed and boxed
    //@ requires s == 5 && b == 5;
    public static void increment(Short s, Byte b) {
        s++;
        --b;
        //@ assert s == 6 && \typeof(s) == \type(Short);
        //@ assert b == 4 && \typeof(b) == \type(Byte);
    }

    //@ requires s == 5;
    public static void wrong_increment(Short s) {
        s++;
        //@ assert false;
    }

    //@ requires s == 32767;
    public static void wrong_incrementOverflow(Short s) {
        s++; // out of range in safe math mode
    }

    //@ requires b == -128;
    public static void wrong_decrementOverflow(Byte b) {
        b--; // out of range in safe math mode
    }

    //@ requires s == 32767;
    //@ code_java_math
    public static void incrementWraps(Short s) {
        s++;
        //@ assert s == -32768;
    }
}
