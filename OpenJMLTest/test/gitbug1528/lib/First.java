public class First {
    //@ ensures \result == 1;
    //@ pure
    public static int one() { return 1; }
}

class Second {
    public static int f = 0;
    //@ ensures \result == 2;
    //@ pure
    public static int two() { return 2; }
}
