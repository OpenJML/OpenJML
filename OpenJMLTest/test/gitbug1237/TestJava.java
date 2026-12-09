// A field in one spec case's frame but not another active case's frame is not written by the callee (#1237)
public class TestJava {
    public int f, g;

    //@ requires true;
    //@ assignable this.f, this.g;
    //@ also
    //@ requires true;
    //@ assignable this.f;
    public void m() { f = 1; }

    // m may write only f: g is neither checked against this frame nor havoced
    //@ requires o != null;
    //@ assignable o.f;
    public static void caller(TestJava o) {
        int k = o.g;
        o.m();
        //@ check o.g == k;
    }

    // o.f is written by m and is outside this frame
    //@ requires o != null;
    //@ assignable \nothing;
    public static void callerBad(TestJava o) {
        o.m();
    }
}
