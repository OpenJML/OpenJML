// (#1487) The guard of a code spec case at a call that might run an override is independent of the other cases, also if the
// method has a non-null parameter, whose nullity precondition is common to the cases
public class TestJava {
    static class Last {
        //@ public normal_behavior
        //@   ensures \result >= 0;
        //@ also public code normal_behavior
        //@   ensures \result == 0;
        //@ pure
        public int m(Object x) { return 0; }
    }

    static class First {
        //@ public code normal_behavior
        //@   ensures \result == 0;
        //@ also public normal_behavior
        //@   ensures \result >= 0;
        //@ pure
        public int m(Object x) { return 0; }
    }

    static final class Fin extends Last { }

    static void last(Last k) {
        int a = k.m("a");
        //@ check a >= 0;
        //@ check a == 0; // ERROR: an override of m might run
    }

    static void first(First k) {
        int a = k.m("a"); // no precondition failure
        //@ check a >= 0;
        //@ check a == 0; // ERROR: an override of m might run
    }

    static void exact(Fin k) {
        int a = k.m("a");
        //@ check a == 0;
    }

    static void nullArgument(First k, /*@ nullable */ Object x) {
        k.m(x); // ERROR: x might be null
    }

    public static void main(String... args) {
        last(new Last() { public int m(Object x) { return 1; } });
        first(new First() { public int m(Object x) { return 1; } });
        exact(new Fin());
        System.out.println("END");
    }
}
