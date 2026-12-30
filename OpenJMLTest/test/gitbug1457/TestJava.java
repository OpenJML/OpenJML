// Object.toString's general case is behavior: an override may throw, and a caller must allow for that (#1457)
public class TestJava {
    public static class Throws {
        //@ represents toStringModeled = false;
        public String toString() { throw new IllegalStateException(); }
    }

    public static class Normal {
        //@ represents toStringModeled = false;
        //@ also public normal_behavior
        //@   assignable \nothing;
        //@   ensures \result.length() == 2;
        public String toString() { return "ok"; }
    }

    // The postcondition is still inherited
    public static class Wrong {
        public String toString() { return "ok"; } // ERROR
    }

    //@ public normal_behavior
    public static void callsUnknown(Object o) {
        String s = o.toString(); // ERROR: may throw
    }

    //@ public behavior
    //@   signals_only RuntimeException;
    public static void allowsException(Object o) {
        String s = o.toString();
        //@ check s != null;
        //@ check o.toStringModeled ==> s.chars == o.modelString;
    }

    //@ public normal_behavior
    public static void callsNormal(Normal n) {
        String s = n.toString();
        //@ check s.length() == 2;
    }
}
