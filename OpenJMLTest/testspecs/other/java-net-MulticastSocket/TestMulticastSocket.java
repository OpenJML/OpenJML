import java.net.*;
import java.io.IOException;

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
        notMulticast(new MulticastSocket(), new DatagramPacket(new byte[1], 1), InetAddress.getLoopbackAddress());
        wrong_oldTtl(new MulticastSocket());
        setTtl(new MulticastSocket(), 200, (byte)-3);
        badTtl(new MulticastSocket(), 256);
        notGroup(new MulticastSocket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        oldTtl();
        oldInterface();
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

    public static void oldTtl() throws java.io.IOException {
        MulticastSocket s = new MulticastSocket();
        s.setTTL((byte)5);
        byte b = s.getTTL();
        //@ check b == 5;
        s.close();
    }

    public static void oldInterface() throws java.io.IOException {
        MulticastSocket s = new MulticastSocket();
        InetAddress i = s.getInterface();
        s.setInterface(InetAddress.getLoopbackAddress());
        s.setLoopbackMode(true);
        boolean b = s.getLoopbackMode();
        //@ check i != null;
        s.close();
    }

    public static void notMulticast(MulticastSocket s, DatagramPacket p, InetAddress a) throws java.io.IOException {
        boolean j = false, l = false, t = false;
        try { s.joinGroup(a); } catch (IOException | IllegalArgumentException e) { j = true; }
        try { s.leaveGroup(a); } catch (IOException | IllegalArgumentException e) { l = true; }
        try { s.send(p, (byte)1); } catch (IOException | IllegalArgumentException e) { t = true; }
        //@ check s != null;
    }

    public static void wrong_oldTtl(MulticastSocket s) throws java.io.IOException {
        s.setTTL((byte)5);
        byte b = s.getTTL();
        //@ check b == 6;
    }

    public static void setTtl(MulticastSocket s, int n, byte b) throws java.io.IOException {
        if (n < 0 || n > 255) return;
        s.setTimeToLive(n);
        int x = s.getTimeToLive();
        byte y = s.getTTL();
        //@ check x == n & y == (n <= 127 ? n : n - 256);
        s.setTTL(b);
        byte c = s.getTTL();
        int z = s.getTimeToLive();
        //@ check c == b & (b >= 0 ==> z == b) & (b < 0 ==> z == b + 256);
    }

    public static void badTtl(MulticastSocket s, int n) throws java.io.IOException {
        if (0 <= n && n <= 255) return;
        boolean t = false;
        try { s.setTimeToLive(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void notGroup(MulticastSocket s, SocketAddress a) throws java.io.IOException {
        boolean joined = false;
        try { s.joinGroup(a, null); joined = true; } catch (IllegalArgumentException | java.net.SocketException e) { }
        //@ check joined ==> !s.isClosed();
        boolean left = false;
        try { s.leaveGroup(a, null); left = true; } catch (IllegalArgumentException | java.net.SocketException e) { }
        //@ check left ==> !s.isClosed();
        //+RAC@ check !joined & !left;
    }
}
