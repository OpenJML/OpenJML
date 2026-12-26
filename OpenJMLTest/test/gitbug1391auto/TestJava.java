// Under --esc-bv=auto, the bit operation in Q.h()'s spec is found only during SMT translation, which then
// translates the method as --esc-bv=mixed: the String literals stay in the Strings theory (#1388, #1391)
public class TestJava {
    public static void literal(Q q) {
        int v = q.k();
        String s = "xy";
        //@ check s.length() == 2; // OK
        //@ check s.charAt(1) == 'y'; // OK
        //@ check false; // ERROR
    }
    public static void equalsLiteral(Q q) {
        int v = q.k();
        boolean b = "ab".equals("ab");
        //@ check b; // OK
        //@ check false; // ERROR
    }
}

abstract class P {
    public int x;
    public int y;
    //@ public normal_behavior
    //@   reads x, y;
    //@ public model pure int h();

    //@ public normal_behavior
    //@   ensures \result == h();
    //@ pure
    public abstract int k();
}

class Q extends P {
    //@ also public normal_behavior
    //@   reads x, y;
    //@   ensures \result == (x ^ y);
    //@ public model pure int h();

    //@ pure
    public int k() { return x ^ y; }
}
