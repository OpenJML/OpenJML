// wrong() does not satisfy its specification, but it is not verified, since this file is not listed
public class Basic {
    //@ ensures \result > 0;
    //@ pure
    public static int m() { return 5; }

    //@ ensures \result == 9;
    //@ pure
    public static int wrong() { return 8; }
}
