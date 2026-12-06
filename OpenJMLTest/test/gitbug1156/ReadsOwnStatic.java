// A pure constructor cannot rely on its own class's static invariants (#1156)
public class ReadsOwnStatic {
    public static final Integer DEFAULT = 7;
    //@ public static invariant DEFAULT != null && DEFAULT == 7;
    public final int v;
    public static final ReadsOwnStatic R = new ReadsOwnStatic();

    //@ public normal_behavior
    //@   ensures v == 7;
    //@ pure
    public ReadsOwnStatic() { v = DEFAULT; }
}
