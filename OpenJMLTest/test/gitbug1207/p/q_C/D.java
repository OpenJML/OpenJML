package p.q_C;

public class D {
    public static final int c = Integer.max(3, 3);
    public static int s = 3;
    public final int f = Integer.max(3, 3);

    //@ ensures \result == 3;
    //@ pure
    public static int m() { return 3; }
}
