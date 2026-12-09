// \invariant_for of a field whose type's invariant mentions \invariant_for again (#1212)
public class TestJava {
    public static class N {
        public /*@ nullable */ N next;
        public int k;
        //@ public invariant k >= 0;
        //@ public invariant next != null ==> \invariant_for(next);

        //@ pure
        public int get() { return k; }
    }

    // Two classes whose invariants refer to each other
    public static class T {
        public /*@ nullable */ U u;
        public int t;
        //@ public invariant t >= 0;
        //@ public invariant u != null ==> \invariant_for(u);
    }

    public static class U {
        public /*@ nullable */ T t;
        public int v;
        //@ public invariant v >= 0;
        //@ public invariant t != null ==> \invariant_for(t);
    }

    public static int m(N n) {
        return n.get();
    }

    //@ requires \invariant_for(n);
    public static void stepDown(N n) {
        //@ check n.k >= 0;
        if (n.next != null) {
            //@ check \invariant_for(n.next);
            //@ check n.next.k >= 0;
        }
    }

    //@ requires \invariant_for(x);
    public static void mutual(T x) {
        //@ check x.t >= 0;
        if (x.u != null) {
            //@ check x.u.v >= 0;
        }
    }

    // Each N in the array satisfies its invariant
    //@ requires \nonnullelements(a);
    public static void array(N[] a) {
        if (a.length > 0) {
            //@ check a[0].k >= 0;
        }
    }

    //@ requires \invariant_for(n);
    public static void bad(N n) {
        //@ check n.k > 0; // fails: k may be 0
    }
}
