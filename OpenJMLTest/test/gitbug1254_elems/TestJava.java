// The data groups of all elements of an array (a[*].g) or of a \seq (s.g) in maps clauses and frames (#1254)
public class TestJava {
    static class Elem {
        //@ spec_public
        int k; //@ in equalityState;
        //@ public normal_behavior
        //@   assignable k;
        //@   ensures k == v;
        public void set(int v) { k = v; }
    }

    static class ABox {
        //@ spec_public
        final Elem[] es; //@ maps es[*].equalityState \into equalityState;
        //@ public invariant es != null && es.length == 2 && es[0] != null && es[1] != null;
        //@ public invariant es[0] != es[1];

        //@ requires es.length == 2 && es[0] != null && es[1] != null && es[0] != es[1];
        //@ pure
        ABox(Elem[] es) { this.es = es; }

        //@ public normal_behavior
        //@   reads this.equalityState;
        //@   ensures \result == es[0].k + es[1].k;
        //@ public model pure int sum();

        // a write to an element is within this.equalityState
        //@ public normal_behavior
        //@   assignable equalityState;
        public void setFirst() { es[0].k = 1; } // verifies

        // a write to an object that is not an element is not
        //@ public normal_behavior
        //@   requires x != es[0] && x != es[1];
        //@   assignable equalityState;
        public void setOther(Elem x) { x.k = 1; } // ERROR

        //@ public normal_behavior
        //@   assignable equalityState;
        public void touch() {}
    }

    static class SBox {
        //@ public model \seq<Elem> vals; in objectState;
        //@ public model \datagroup contents; maps vals.equalityState \into contents;

        //@ public normal_behavior
        //@   requires vals.length > 0 && vals[0] != null;
        //@   reads contents, vals;
        //@   ensures \result == vals[0].k;
        //@ public model pure int first();

        //@ public normal_behavior
        //@   assignable contents;
        public void touch() {}
    }

    // reads frames: a change to a non-element keeps the value
    public static void arrayReadsOther(ABox a, Elem x) {
        //@ assume x != a.es[0] && x != a.es[1];
        //@ ghost int s = a.sum();
        x.set(5);
        //@ check a.sum() == s; // verifies
    }

    // reads frames: a change to an element may change the value
    public static void arrayReadsElem(ABox a) {
        //@ ghost int s = a.sum();
        a.es[0].set(a.es[0].k == 0 ? 1 : 0);
        //@ check a.sum() == s; // ERROR
    }

    // havoc: a call that assigns a.equalityState may change the elements
    public static void arrayHavocElem(ABox a) {
        int k = a.es[0].k;
        a.touch();
        //@ check a.es[0].k == k; // ERROR
    }

    // havoc: but not other objects
    public static void arrayHavocOther(ABox a, Elem x) {
        //@ assume x != a.es[0] && x != a.es[1];
        int k = x.k;
        a.touch();
        //@ check x.k == k; // verifies
    }

    public static void seqReadsOther(SBox b, Elem x) {
        //@ assume b.vals.length > 0 && b.vals[0] != null && !b.vals.contains(x);
        //@ ghost int s = b.first();
        x.set(5);
        //@ check b.first() == s; // verifies
    }

    public static void seqReadsElem(SBox b, Elem e) {
        //@ assume b.vals.length > 0 && b.vals[0] == e;
        //@ ghost int s = b.first();
        e.set(e.k == 0 ? 1 : 0);
        //@ check b.first() == s; // ERROR
    }

    public static void seqHavocElem(SBox b, Elem e) {
        //@ assume b.vals.length > 0 && b.vals[0] == e;
        int k = e.k;
        b.touch();
        //@ check e.k == k; // ERROR
    }

    public static void seqHavocOther(SBox b, Elem x) {
        //@ assume !b.vals.contains(x);
        int k = x.k;
        b.touch();
        //@ check x.k == k; // verifies
    }

    // a[*].g named directly in a frame
    static class DBox {
        //@ spec_public
        final Elem[] es;
        //@ public invariant es.length == 2 && es[0] != null && es[1] != null && es[0] != es[1];
        //@ requires es.length == 2 && es[0] != null && es[1] != null && es[0] != es[1];
        DBox(Elem[] es) { this.es = es; }

        //@ public normal_behavior
        //@   assignable es[*].equalityState;
        public void touch() { es[1].k = 3; } // verifies

        //@ public normal_behavior
        //@   assignable es[*].equalityState;
        public void touchOther(Elem x) { x.k = 3; } // ERROR
    }

    public static void directHavocElem(DBox d) {
        int k = d.es[0].k;
        d.touch();
        //@ check d.es[0].k == k; // ERROR
    }

    public static void directHavocOther(DBox d, Elem x) {
        //@ assume x != d.es[0] && x != d.es[1];
        int k = x.k;
        d.touch();
        //@ check x.k == k; // verifies
    }

    // the callee's frame is within the caller's
    //@ requires d.es.length == 2;
    //@ assignable d.es[*].equalityState;
    public static void callerFrame(DBox d) { d.touch(); } // verifies
}
