// RAC: a pure constructor neither checks its own class's static invariants nor its static non-null
// fields, so <clinit> may call it; an impure one still does (#1156)
public class R {
    public final int v;
    public static final R ZERO = new R(0);
    //@ public static invariant ZERO.v == 0;

    //@ public normal_behavior
    //@   ensures this.v == v;
    //@ pure
    public R(int v) { this.v = v; }

    public static void main(String... args) {
        System.out.println(new R(3).v + " " + ZERO.v + " " + S.K.v);
    }
}

class S {
    public static boolean made;
    public final int v;
    public static final S K = new S();
    //@ public static invariant K != null && K.v == 1;

    //@ public normal_behavior
    //@   assignable made;
    public S() { made = true; v = 1; }
}
