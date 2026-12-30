package r;

public class C {
    public static final int c = Integer.max(5, 5);
    public static int s = 5;
    public final int f = Integer.max(5, 5);

    //@ ensures \result == 5;
    //@ pure
    public static int m() { return 5; }
}
