public class Lib {
    public int k;

    //@ public normal_behavior
    //@   ensures \result == k;
    //@ pure
    public int get() { return k; }
}
