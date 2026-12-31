public class Early {
    //@ ensures \result > 0;
    //@ pure
    public static int wrong() { return -1; } // Not reported, since this file is not listed
}
