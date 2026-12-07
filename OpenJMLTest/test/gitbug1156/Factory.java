// A static factory called by <clinit> still asserts the static invariants at entry; here it is a real
// defect, since make(1) returns ONE before ONE is assigned (#1156)
public class Factory {
    public final int v;
    public static final Factory ONE = make(1);
    //@ public static invariant ONE != null && ONE.v == 1;

    //@ public normal_behavior
    //@   ensures this.v == v;
    //@ pure
    private Factory(int v) { this.v = v; }

    //@ public normal_behavior
    //@   ensures \result != null && \result.v == v;
    //@ pure
    public static Factory make(int v) { return v == 1 ? ONE : new Factory(v); }
}
