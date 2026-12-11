// The well-definedness check of an invariant assumed on entry to a client method is reported
// at the invariant, in that method (#1154)
public class D {
    public final int s;
    public static final D ZERO = new D(0);
    //@ public static invariant ZERO != null && ZERO.gs() == 0; // gs's precondition is not known for ZERO

    //@ ensures this.s == s;
    //@ pure
    public D(int s) { this.s = s; }

    //@ requires s >= 0;
    //@ ensures \result == this.s;
    //@ pure
    public int gs() { return s; }
}
