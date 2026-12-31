package q;
public class B {
    public int f;

    //@ protected normal_behavior
    //@   requires x > 0;
    //@   ensures f == x;
    //@ pure
    protected B(int x) { f = x; }
}
