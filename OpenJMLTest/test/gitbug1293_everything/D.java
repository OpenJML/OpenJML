// A callee writing \everything in a loop with an inferred frame is reported, also when the caller's frame is
// \everything; a caller with a narrower frame gets the report from the call itself, not a second one (#1293)
public class D {
    public int f;

    public void noFrame() { }

    //@ public normal_behavior
    //@   assignable \everything;
    public void everything() { }

    //@ requires 0 <= n;
    //@ assignable \everything;
    public void callerEverything(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) noFrame();
    }

    //@ requires 0 <= n;
    //@ assignable \everything;
    public void callerEverythingExplicit(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) everything();
    }

    //@ requires 0 <= n;
    //@ assignable this.f;
    public void callerFrame(int n) {
        //@ loop_invariant 0 <= i <= n;
        //@ loop_decreases n - i;
        for (int i = 0; i < n; i++) noFrame();
    }

    // outside a loop, a caller writing \everything is not warned
    //@ assignable \everything;
    public void noLoop() {
        noFrame();
    }
}
