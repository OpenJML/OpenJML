package p.q;

public class C_D {
    public static final int c = Integer.max(4, 4);
    public static int s = 4;
    public final int f = Integer.max(4, 4);

    //@ ensures \result == 4;
    //@ pure
    public static int m() { return 4; }
}
