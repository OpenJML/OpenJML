// A pure method that calls equals is rejected; the Assignable error is reported once per call (#1365)
public class TestJava {
    //@ pure
    public static boolean same(Object a, Object b) {
        return a.equals(b); // ERROR: equals assigns a.privateState
    }
}
