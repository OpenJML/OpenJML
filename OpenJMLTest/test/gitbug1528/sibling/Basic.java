public class Basic {
    //@ ensures \result < 0; // Not used
    //@ pure
    public static int m() { return 5; }
    public static int wrong() { return 8; }
}
