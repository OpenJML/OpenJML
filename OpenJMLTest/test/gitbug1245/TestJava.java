// #1245: an inherited postcondition that calls a model method the receiver's class overrides binds the
// override's formals to the call's arguments.
public class TestJava {

    public static void eqConsistent(Q a, Q t, Object s) {
        //@ assume !(s instanceof Q);
        //@ assume !a.eq(s);
        //@ assume a.eq(t);
        //@ check false; // ERROR: the assumptions are consistent
    }

    public static void eqValue(Q a, Q t) {
        //@ check a.eq(t); // from P.eq's postcondition and Q.isEq
    }

    public static void equalsConsistent(F a, F t, Object s) {
        //@ assume !(s instanceof F);
        //@ assume !a.equals(s);
        //@ assume a.equals(t);
        //@ check false; // ERROR: the assumptions are consistent
    }

    public static void equalsValue(F a, F t) {
        //@ check a.equals(t); // from E.equals's postcondition and F.isEqualTo
    }
}

abstract class P {
    //@ public normal_behavior
    //@   reads this.equalityState, obj.equalityState;
    //@ public model pure boolean isEq(nullable Object obj);

    //@ public normal_behavior
    //@   ensures \result == isEq(x);
    //@ pure
    public abstract boolean eq(/*@ nullable */ Object x);
}

class Q extends P {
    //@ also public normal_behavior
    //@   reads this.equalityState, obj.equalityState;
    //@   ensures \result == (obj instanceof Q);
    //@ public model pure boolean isEq(nullable Object obj);

    //@ also public normal_behavior
    //@   ensures !(x instanceof Q) ==> !\result;
    //@ pure
    public boolean eq(/*@ nullable */ Object x) { return x instanceof Q; }
}

abstract class E {
    //@ also public normal_behavior
    //@   ensures \result == isEqualTo(x);
    //@ pure
    public abstract boolean equals(/*@ nullable */ Object x);
}

class F extends E {
    //@ also public normal_behavior
    //@   reads this.equalityState, obj.equalityState;
    //@   ensures \result == (obj instanceof F);
    //@ public model pure boolean isEqualTo(nullable Object obj);

    //@ also public normal_behavior
    //@   ensures !(x instanceof F) ==> !\result;
    //@ pure
    public boolean equals(/*@ nullable */ Object x) { return x instanceof F; }
}
