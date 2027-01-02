// A model field (h) contains a data group (grp) into which maps clauses put the equalityState of other objects.
// A write to such a location, by a call or an assignment, may change the model field (#1386)
public class TestJava {
    public static final class Elem {
        public int k; //@ in equalityState;
        public int other;
    }

    public static class D {
        //@ public model \bigint h;
        //@ public model nullable Object grp; in h;
        //@ public model \seq<Elem> vals;
        //@ maps vals.equalityState \into grp;
        public Elem one = new Elem(); //@ maps one.equalityState \into grp;
        public int own; //@ in grp;
    }

    //@ public normal_behavior
    //@   assignable o.equalityState;
    public static void touch(Elem o) { }

    //@ requires a.vals.length > 0 && a.vals[0] == e;
    public static void setCall(D a, Elem e) {
        //@ ghost \bigint u = a.h;
        touch(e);
        //@ check u == a.h; // ERROR
    }

    //@ requires a.vals.length > 0 && a.vals[0] == e;
    public static void setAssign(D a, Elem e) {
        //@ ghost \bigint u = a.h;
        e.k = 5;
        //@ check u == a.h; // ERROR
    }

    //@ requires a.one == e;
    public static void singleCall(D a, Elem e) {
        //@ ghost \bigint u = a.h;
        touch(e);
        //@ check u == a.h; // ERROR
    }

    public static void singleAssign(D a) {
        //@ ghost \bigint u = a.h;
        a.one.k = 5;
        //@ check u == a.h; // ERROR
    }

    public static void ownAssign(D a) {
        //@ ghost \bigint u = a.h;
        a.own = 5;
        //@ check u == a.h; // ERROR
    }

    // The value is kept if the written object is not mapped into the group

    //@ requires a.vals.length == 0 && a.one != e;
    public static void unrelated(D a, Elem e) {
        //@ ghost \bigint u = a.h;
        touch(e);
        //@ check u == a.h;
        e.k = 5;
        //@ check u == a.h;
    }

    // ... or the written field is not in the mapped group
    //@ requires a.one == e;
    public static void otherField(D a, Elem e) {
        //@ ghost \bigint u = a.h;
        e.other = 5;
        //@ check u == a.h;
    }
}
