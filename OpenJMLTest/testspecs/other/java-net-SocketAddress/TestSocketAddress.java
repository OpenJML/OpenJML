import java.net.*;

public class TestSocketAddress {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        System.out.println("DONE");
    }

    static class Sub extends SocketAddress {
        //@ public normal_behavior ensures true;
        //@ pure
        public Sub() { super(); }
    }

    public static void construct() {
        SocketAddress a = new Sub();
        SocketAddress b = new Sub();
        //@ check a != b;
    }

    public static void wrong_construct() {
        SocketAddress a = new Sub();
        SocketAddress b = new Sub();
        //@ check a == b;
    }
}
