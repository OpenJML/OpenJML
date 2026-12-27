// ESC reports the checks at the end of static initialization with the labels RAC uses (#1399)
public class TestJava {
    public static /*@ non_null */ Object o;
}

class Inv {
    public static int count = 1;
    //@ public static invariant count >= 0;

    static {
        count = -1;
    }
}
