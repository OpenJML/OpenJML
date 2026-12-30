package p.q;

public class C {
    public static final int c = Integer.max(1, 1);
    public static int s = 1;
    public final int f = Integer.max(1, 1);

    //@ ensures \result == 1;
    //@ pure
    public static int m() { return 1; }
}
