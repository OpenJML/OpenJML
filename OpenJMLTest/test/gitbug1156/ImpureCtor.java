// A constructor that is not pure still asserts its class's static invariants at entry (#1156)
public class ImpureCtor {
    public static boolean made;
    public static final ImpureCtor K = new ImpureCtor();
    //@ public static invariant K != null;

    //@ public normal_behavior
    //@   assignable made;
    public ImpureCtor() { made = true; }
}
