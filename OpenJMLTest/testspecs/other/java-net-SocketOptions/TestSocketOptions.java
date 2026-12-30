import java.net.*;

public class TestSocketOptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values();
        System.out.println("DONE");
    }

    public static void values() {
        int t = SocketOptions.SO_TIMEOUT, l = SocketOptions.SO_LINGER;
        //@ check t == 0x1006 & l == 128;
    }

    public static void wrong_values() {
        int t = SocketOptions.SO_TIMEOUT, l = SocketOptions.SO_LINGER;
        //@ check !(t == 0x1006 & l == 128);
    }
}
