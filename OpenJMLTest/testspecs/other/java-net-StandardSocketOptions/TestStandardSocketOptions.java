import java.net.*;

public class TestStandardSocketOptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        names();
        wrong_names_1();
        wrong_names_2();
        wrong_names_3();
        System.out.println("DONE");
    }

    public static void names() {
        String s = StandardSocketOptions.SO_KEEPALIVE.name();
        //@ check s.equals("SO_KEEPALIVE");
        String t = StandardSocketOptions.TCP_NODELAY.name();
        //@ check t.equals("TCP_NODELAY");
        String u = StandardSocketOptions.IP_MULTICAST_IF.name();
        //@ check u.equals("IP_MULTICAST_IF");
    }

    public static void wrong_names_1() {
        String s = StandardSocketOptions.SO_KEEPALIVE.name();
        //@ check !(s.equals("SO_KEEPALIVE"));
    }

    public static void wrong_names_2() {
        String s = StandardSocketOptions.SO_KEEPALIVE.name();
        String t = StandardSocketOptions.TCP_NODELAY.name();
        //@ check !(t.equals("TCP_NODELAY"));
    }

    public static void wrong_names_3() {
        String s = StandardSocketOptions.SO_KEEPALIVE.name();
        String t = StandardSocketOptions.TCP_NODELAY.name();
        String u = StandardSocketOptions.IP_MULTICAST_IF.name();
        //@ check !(u.equals("IP_MULTICAST_IF"));
    }
}
