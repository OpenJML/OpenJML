// a.length is final, but reading it reads a: a non-final a must be in the reads clause (#896)
public class Length {
    public int[] a = new int[3];
    public final int[] fa = new int[3];

    //@ reads \nothing;
    //@ ensures \result == a.length;
    public /*@ pure */ int len() { return a.length; }

    //@ reads a;
    //@ ensures \result == a.length;
    public /*@ pure */ int lenOK() { return a.length; }

    //@ reads \nothing;
    //@ ensures \result == fa.length;
    public /*@ pure */ int flen() { return fa.length; }
}
