// Has bodies, initializers, and JML members
public class Members {
    //@ public model int mf;
    private int v = 1; //@ in mf;
    //@ private represents mf = v;
    //@ public ghost int gh = 2;
    /*@ spec_public */ private int f = twice(3);
    public static final int K = 7;
    static int[] tab;
    static { tab = new int[3]; for (int i = 0; i < 3; i++) tab[i] = i; }
    { f = f + 1; }
    private final int blank;

    public Members() { blank = 1; }

    //@ private normal_behavior
    //@   requires -1000 < i < 1000;
    private static int twice(int i) { return 2*i; }

    //@ public normal_behavior
    //@   ensures \result == f;
    //@ pure
    public int get() { return f; }

    //@ public normal_behavior
    //@   ensures \result > 0;
    //@ pure
    public static int body() {
        Runnable r = () -> { int q = 0; };
        Object o = new Object() { public String toString() { return "x"; } };
        class Local { int z; }
        return new Local().z + 5;
    }

    //@ public normal_behavior
    //@   ensures \result == i;
    //@ model public static pure int same(int i) { return i; }
}
