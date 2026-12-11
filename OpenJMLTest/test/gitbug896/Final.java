// A final field is not part of the heap: it needs no reads entry (#896)
public class Final {
    public final int k = 5;
    public static final int[] sa = new int[3];
    public int x;

    //@ reads \nothing;
    //@ ensures \result == k;
    public /*@ pure */ int getK() { return k; }

    //@ reads \nothing;
    //@ ensures \result == sa.length;
    public /*@ pure */ static int len() { return sa.length; }

    //@ reads \nothing;
    //@ ensures \result == x;
    public /*@ pure */ int getX() { return x; } // ERROR: x is not final
}
