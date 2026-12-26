// Object.hashCode's identityHashCode case holds only when the dynamic type is exactly Object (#1263)
public class TestJava {
    static class P {
        /*@ also public normal_behavior
          @   reads this.equalityState;
          @   ensures \result == 42;
          @ public model pure int theHashCode();
          @*/
        //@ also public normal_behavior
        //@   ensures \result == 42;
        //@ pure
        @Override public int hashCode() { return 42; }
    }

    public static void viaObject(P p) {
        Object o = p;
        int h = o.hashCode();
        //@ check h == System.identityHashCode(p); // ERROR: P.hashCode returns 42
    }

    public static void exactObject() {
        Object o = new Object();
        int h = o.hashCode();
        //@ check h == System.identityHashCode(o); // verifies: the dynamic type is exactly Object
    }
}
