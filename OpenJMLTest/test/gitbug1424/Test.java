// A model program case must not hide the callee's exceptional case (#1424)
public class Test {

    //@ public normal_behavior
    //@   ensures true;
    //@ spec_pure helper
    public static native boolean ok(int i);

    //@ public normal_behavior
    //@   requires ok(i);
    //@   { return i; }
    //@ also public exceptional_behavior
    //@   requires !ok(i);
    //@   signals_only NumberFormatException;
    //@ pure
    public static native int prog(int i);

    static void wrong_neverThrows(int i) {
        boolean threw = false;
        try {
            prog(i);
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_alwaysThrows(int i) {
        boolean threw = false;
        try {
            prog(i);
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void throwsIffNotOk(int i) {
        boolean threw = false;
        int r = i;
        try {
            r = prog(i);
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw <==> !ok(i);
        //@ assert r == i;
    }

    //@ requires ok(i);
    static void normal(int i) {
        int r = prog(i);
        //@ assert r == i;
    }
}
