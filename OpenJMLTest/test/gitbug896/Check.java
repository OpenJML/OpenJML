// #896: a spec case's explicit requires and ensures may read only that case's reads set,
// the formals and \result; implicit preconditions are exempt
public abstract class Check {
    public boolean flag;
    public int x, y;
    //@ public invariant y >= 0;  // implicit precondition: not checked against reads

    // OK: requires and ensures within reads
    //@ public normal_behavior
    //@   requires flag;
    //@   reads x, flag;
    //@   ensures \result == x;
    //@ pure
    public int ok() { return x; }

    // ERROR: requires reads flag, not in reads
    //@ public normal_behavior
    //@   requires flag;
    //@   reads x;
    //@ pure
    public int badRequires() { return x; }

    // ERROR: ensures reads y, not in reads
    //@ public normal_behavior
    //@   reads x;
    //@   ensures \result == x && y >= 0;
    //@ pure
    public int badEnsures() { return x; }

    // Per case: the second case's requires reads flag, which only the first case's reads holds
    //@ public normal_behavior
    //@   requires flag;
    //@   reads flag, x;
    //@   ensures \result == x;
    //@ also public normal_behavior
    //@   requires !flag;
    //@   reads y;
    //@   ensures \result == y;
    //@ pure
    public abstract int perCase();

    // OK: formals and \result need no reads; a non-null formal's implicit precondition is exempt
    //@ public normal_behavior
    //@   requires 0 < i < 100;
    //@   reads \nothing;
    //@   ensures \result == i + 1;
    //@ pure
    public int formals(int i, Check c) { return i + 1; }

    // OK: no reads clause means \everything
    //@ public normal_behavior
    //@   requires flag;
    //@   ensures \result == y;
    //@ pure
    public int noReads() { return y; }

    // ERROR, bodiless: ensures reads y, not in reads
    //@ public normal_behavior
    //@   reads x;
    //@   ensures \result == y;
    //@ pure
    public abstract int abs();

    // ERROR, bodiless: ensures may dereference null
    //@ public normal_behavior
    //@   ensures \result == o.x;
    //@ pure
    public abstract int absNull(/*@ nullable */ Check o);

    // OK, bodiless
    //@ public normal_behavior
    //@   requires o != null;
    //@   reads o.x;
    //@   ensures \result == o.x;
    //@ pure
    public abstract int absOk(/*@ nullable */ Check o);

    //@ public normal_behavior
    //@   reads flag;
    //@   ensures \result == flag;
    //@ pure
    public boolean isFlag() { return flag; }

    // ERROR: requires calls a method that reads flag, not in reads
    //@ public normal_behavior
    //@   requires isFlag();
    //@   reads x;
    //@ pure
    public int badCall() { return x; }
}
