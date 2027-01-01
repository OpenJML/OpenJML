public class Changed {
    //@ ensures \result == 1;
    //@ pure
    public static int m() { return 1; }

    public int added(int k) { return k; }

    int newField;
}
