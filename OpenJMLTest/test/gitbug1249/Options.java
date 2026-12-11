// Issue #1249: a bad --solver-seed, --timeout or --timeout-method value is warned about once per run,
// not once per method proved
public class Options {
    //@ ensures \result == i;
    public static int m1(int i) { return i; }

    //@ ensures \result == i;
    public static int m2(int i) { return i; }

    //@ ensures \result == i;
    public static int m3(int i) { return i; }
}
