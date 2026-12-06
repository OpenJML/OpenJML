// A pure constructor still assumes the static invariants of other classes (#1156)
public class OtherStatic {
    public final int v;

    //@ public normal_behavior
    //@   ensures v == 1;
    //@ pure
    public OtherStatic() { v = PureCtor.ONE.v; }
}
