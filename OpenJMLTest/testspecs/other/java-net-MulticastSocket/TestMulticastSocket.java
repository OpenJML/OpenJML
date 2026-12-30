import java.net.*;

public class TestMulticastSocket {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        ttl(new MulticastSocket());
        wrong_ttl_1(new MulticastSocket());
        wrong_ttl_2(new MulticastSocket());
        onPort(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_onPort(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        System.out.println("DONE");
    }

    public static void construct() throws java.io.IOException {
        MulticastSocket s = new MulticastSocket();
        //@ check s.isBound() & !s.isClosed();
        MulticastSocket t = new MulticastSocket(null);
        //@ check !t.isBound();
    }

    public static void ttl(MulticastSocket s) throws java.io.IOException {
        s.setTimeToLive(3);
        int n = s.getTimeToLive();
        //@ check 0 <= n <= 255;
        boolean thrown = false;
        try { s.setTimeToLive(256); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_1() throws java.io.IOException {
        MulticastSocket s = new MulticastSocket();
        //@ check !(s.isBound() & !s.isClosed());
    }

    public static void wrong_construct_2() throws java.io.IOException {
        MulticastSocket t = new MulticastSocket(null);
        //@ check t.isBound();
    }

    public static void wrong_ttl_1(MulticastSocket s) throws java.io.IOException {
        s.setTimeToLive(3);
        int n = s.getTimeToLive();
        //@ check !(0 <= n <= 255);
    }

    public static void wrong_ttl_2(MulticastSocket s) throws java.io.IOException {
        s.setTimeToLive(3);
        int n = s.getTimeToLive();
        boolean thrown = false;
        try { s.setTimeToLive(256); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void onPort(NetworkInterface n) throws java.io.IOException {
        MulticastSocket s = new MulticastSocket(0);
        s.setNetworkInterface(n);
        NetworkInterface m = s.getNetworkInterface();
        //@ check m != null;
        s.close();
    }

    public static void wrong_onPort(NetworkInterface n) throws java.io.IOException {
        MulticastSocket s = new MulticastSocket(0);
        s.setNetworkInterface(n);
        NetworkInterface m = s.getNetworkInterface();
        //@ check m == null;
        s.close();
    }
}
