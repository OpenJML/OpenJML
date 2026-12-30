import java.net.*;

public class TestNetPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        System.out.println("DONE");
    }

    public static void construct() {
        NetPermission p = new NetPermission("a"), q = new NetPermission("a", null);
        //@ check p != q;
    }

    public static void wrong_construct() {
        NetPermission p = new NetPermission("a"), q = new NetPermission("a", null);
        //@ check p == q;
    }
}
