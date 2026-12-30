// Throwable.toString's general case is normal_behavior, unlike Object.toString's: an override may not throw (#1457)
public class TestJava {
    public static class Throws extends RuntimeException {
        //@ public normal_behavior
        //@ pure
        public Throws() {}
        //@ represents toStringModeled = false;
        public String toString() { throw new IllegalStateException(); } // ERROR
    }

    //@ public normal_behavior
    public static void callsUnknown(Throwable t) {
        String s = t.toString();
        //@ check s != null;
    }

    //@ public normal_behavior
    public static void callsObject(Object o) {
        String s = o.toString(); // ERROR: may throw
    }
}
