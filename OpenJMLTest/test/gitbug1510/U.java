// The report of an undefined call in a specification says when the cause is that the callee may throw (#1510)
public class U {
    public int n;

    //@ ensures \result == n;
    public int notPure() { return n; }    // default: may throw a RuntimeException

    //@ ensures \result == n;
    //@ signals_only IllegalStateException;
    //@ spec_pure
    public int thrower() { if (n < 0) throw new IllegalStateException(); return n; }

    //@ public normal_behavior
    //@   requires n >= 0;
    //@   ensures \result == n;
    //@ also public exceptional_behavior
    //@   requires n < 0;
    //@   signals_only IllegalStateException;
    //@ spec_pure
    public int split() { if (n < 0) throw new IllegalStateException(); return n; }

    public void m1() {
        //@ assert notPure() == n;   // ERROR: may throw
    }

    public void m2() {
        //@ assert thrower() == n;   // ERROR: may throw
    }

    public void m3() {
        //@ assert split() == n;     // ERROR: an ordinary false precondition
    }
}
