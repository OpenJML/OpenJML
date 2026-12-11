// Object.isEqualTo's spec case, inherited by Box, reads obj.equalityState with obj: Object, which does not see
// Box's maps clause; that case's frame then keeps a.isEqualTo(b) when an element of b changes (#1254, #1302)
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
        /*@ also public normal_behavior
          @   reads this.equalityState, (obj instanceof Box ? (Box)obj : null).equalityState;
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
        //@ check !a.isEqualTo(b); // verifies, and is feasible
    }
}
