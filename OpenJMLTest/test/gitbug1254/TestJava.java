// A reads frame includes the locations that maps clauses put into its data groups (#1254)
public class TestJava {
    static class Elem {
        //@ spec_public
        int k; //@ in equalityState;
        //@ public normal_behavior
        //@   assignable k;
        //@   ensures k == v;
        public void set(int v) { k = v; }
        /*@ also public normal_behavior
          @   reads this.equalityState, obj.equalityState;
          @   ensures \result == (obj instanceof Elem && k == ((Elem)obj).k);
          @ public model pure boolean isEqualTo(nullable Object obj);
          @*/
    }

    static class Box {
        //@ spec_public
        final Elem e; //@ maps e.equalityState \into equalityState;
        Box(Elem e) { this.e = e; }

        // maps is expanded with the receiver of the frame, not 'this'
        //@ public normal_behavior
        //@   requires other != this && other.e != e;
        //@   assignable other.equalityState;
        public void writeOther(Box other) { other.e.k = 3; } // verifies

        //@ public normal_behavior
        //@   requires other != this && other.e != e;
        //@   assignable other.equalityState;
        public void writeThis(Box other) { e.k = 3; } // ERROR: this.e.k is not in other.equalityState
        /*@ also public normal_behavior
          @   reads this.equalityState, obj.equalityState;
          @   ensures \result == (obj instanceof Box && e.isEqualTo(((Box)obj).e));
          @ public model pure boolean isEqualTo(nullable Object obj);
          @*/
    }

    // The element's change is in b.equalityState, so a.isEqualTo(b) may change
    public static void elementChanged(Box a, Box b) {
        //@ assume a.e != b.e && a.e.k == 1 && a.isEqualTo(b);
        b.e.set(0);
        //@ ghost boolean r = a.isEqualTo(b);
        //@ check false; // ERROR: the state must not be contradictory
    }

    public static void elementChangedResult(Box a, Box b) {
        //@ assume a.e != b.e && a.e.k == 1 && a.isEqualTo(b);
        b.e.set(0);
        //@ check !a.isEqualTo(b); // verifies
    }

    // A change outside both groups leaves a.isEqualTo(b) unchanged
    public static void otherChanged(Box a, Box b, Elem x) {
        //@ assume x != a.e && x != b.e && a.isEqualTo(b);
        x.set(5);
        //@ check a.isEqualTo(b); // verifies
    }

    //@ public normal_behavior
    //@   assignable b.equalityState;
    public static void writeParam(Box b) { b.e.k = 3; } // verifies
}
