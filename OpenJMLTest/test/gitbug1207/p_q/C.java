package p_q;

public class C {
    public static final int c = Integer.max(2, 2);
    public static int s = 2;
    public final int f = Integer.max(2, 2);

    //@ ensures \result == 2;
    //@ pure
    public static int m() { return 2; }
}
