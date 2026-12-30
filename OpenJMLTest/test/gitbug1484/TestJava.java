// The implicit constructor and accessors of a record are verified against the generated and inherited specifications
// and those in a .jml file (#1484). Lines marked ERROR are expected to be reported; no other check is.
public class TestJava {

    public interface HasX {
        //@ public normal_behavior
        //@   ensures \result > 0;
        //@ spec_pure
        int x();
    }

    public record Unrestricted(int a) { // ERROR: the constructor does not establish the invariant
        //@ public invariant a > 0;
    }

    public record Restricted(int a) {
        //@ public invariant a > 0;

        //@ public normal_behavior
        //@   requires a > 0;
        //@   ensures a() == a;
        //@ pure
        public Restricted {}
    }

    public record Implicit(int x) implements HasX {} // ERROR: x() may be negative

    public record Explicit(int x) implements HasX {
        public int x() { return x; } // ERROR
    }

    // The accessor may rely on the invariant
    public record Positive(int x) implements HasX {
        //@ public invariant x > 0;

        //@ public normal_behavior
        //@   requires x > 0;
        //@   ensures x() == x;
        //@ pure
        public Positive {}
    }

    // All of the generated specifications hold, also for NaN
    public record Values<T>(double d, float f, int[] a, String s, /*@ nullable */ String n, T t) {}

    public static void restricted() {
        Restricted r = new Restricted(1);
        //@ check r.a() == 1;
        Restricted s = new Restricted(0); // ERROR
    }

    // An accessor that implements an interface method also returns the component
    public static void positive(Positive q) {
        Positive p = new Positive(3);
        //@ check p.x() == 3;
        //@ check q.x() > 0;
        //@ check false; // ERROR
    }

    public static void values(String q) {
        Values<String> v = new Values<>(Double.NaN, -0.0f, new int[]{1}, q, null, q);
        //@ check Double.isNaN(v.d()) && v.a()[0] == 1 && v.s() == q && v.n() == null && v.t() == q;
        //@ check false; // ERROR
    }
}
