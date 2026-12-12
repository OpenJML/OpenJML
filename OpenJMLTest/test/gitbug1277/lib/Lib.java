package lib;

public class Lib {
    //@ callable helper;
    public static void api() { helper(); }

    //@ callable pub, helper;
    public static void leaky() { helper(); pub(); }

    //@ callable prot;
    public static void api2() { prot(); }

    public static void open() {}

    //@ callable \nothing;
    private static void helper() {}

    //@ callable \nothing;
    public static void pub() {}

    //@ callable \nothing;
    protected static void prot() {}
}
