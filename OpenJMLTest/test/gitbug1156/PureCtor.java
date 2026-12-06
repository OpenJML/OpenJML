// A pure constructor neither assumes nor asserts its own class's static invariants (#1156),
// so <clinit> may call it before those invariants hold
public class PureCtor {
    public final int v;
    public static final PureCtor ZERO = new PureCtor(0);
    public static final PureCtor ONE = new PureCtor(1);
    //@ public static invariant ZERO.v == 0;
    //@ public static invariant ONE.v == 1;

    //@ public normal_behavior
    //@   ensures this.v == v;
    //@ pure
    public PureCtor(int v) { this.v = v; }

    // Callers keep the static invariants across a pure constructor call
    //@ public normal_behavior
    //@   ensures \result == 5;
    public static int use() { PureCtor p = new PureCtor(5); return p.v + ZERO.v; }
}
