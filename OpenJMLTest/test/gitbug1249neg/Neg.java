// Issue #1249: negative --timeout and --timeout-method values are rejected on the command line
public class Neg {
    //@ ensures \result == i;
    public static int m(int i) { return i; }
}
