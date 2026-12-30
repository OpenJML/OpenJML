import java.net.*;
import java.io.IOException;

public class TestDatagramSocket {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        wrong_construct_5();
        wrong_construct_6();
        wrong_construct_7();
        unbound();
        wrong_unbound_1();
        wrong_unbound_2();
        wrong_unbound_3();
        connect(new DatagramSocket(), InetAddress.getLoopbackAddress());
        wrong_connect_1(new DatagramSocket(), InetAddress.getLoopbackAddress());
        wrong_connect_2(new DatagramSocket(), InetAddress.getLoopbackAddress());
        wrong_connect_3(new DatagramSocket(), InetAddress.getLoopbackAddress());
        wrong_connect_4(new DatagramSocket(), InetAddress.getLoopbackAddress());
        badPort();
        wrong_badPort();
        nullAddress(new DatagramSocket());
        wrong_nullAddress(new DatagramSocket());
        timeout(new DatagramSocket());
        wrong_timeout_1(new DatagramSocket());
        wrong_timeout_2(new DatagramSocket());
        options(new DatagramSocket());
        wrong_options_1(new DatagramSocket());
        wrong_options_2(new DatagramSocket());
        System.out.println("DONE");
    }

    public static void construct() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        //@ check s.isBound();
        //@ check !s.isConnected();
        //@ check !s.isClosed();
        int p = s.getPort();
        //@ check p == -1;
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a == null;
        s.close();
        //@ check s.isClosed();
        p = s.getLocalPort();
        //@ check p == -1;
    }

    public static void unbound() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(null);
        //@ check !s.isBound();
        int p = s.getLocalPort();
        //@ check p == 0;
        s.bind(null);
        //@ check s.isBound();
        s.close();
    }

    public static void connect(DatagramSocket s, InetAddress a) throws java.io.IOException {
        //@ assume !s.isClosed();
        s.connect(a, 5000);
        //@ check s.isConnected();
        /*@ nullable */ InetAddress b = s.getInetAddress();
        //@ check b != null;
        s.disconnect();
        //@ check !s.isConnected();
        //@ check !s.isClosed();
        s.close();
    }

    public static void badPort() throws java.io.IOException {
        boolean thrown = false;
        try { new DatagramSocket(65536); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullAddress(DatagramSocket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null, 5); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void timeout(DatagramSocket s) throws java.io.IOException {
        s.setSoTimeout(1);
        int n = s.getSoTimeout();
        //@ check n >= 0;
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 10);
        boolean thrown = false;
        try { s.receive(p); } catch (IOException e) { thrown = true; }
        /*@ nullable */ InetAddress a = p.getAddress();
        //@ check b.length == 10;
    }

    public static void options(DatagramSocket s) throws java.io.IOException {
        s.setReuseAddress(true);
        s.setBroadcast(s.getBroadcast());
        s.setReceiveBufferSize(1000);
        s.setSendBufferSize(1000);
        s.setTrafficClass(0);
        DatagramSocket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check t == s;
        //@ check !s.isClosed();
    }

    public static void wrong_construct_1() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        //@ check !s.isBound();
    }

    public static void wrong_construct_2() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        //@ check s.isConnected();
    }

    public static void wrong_construct_3() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        //@ check s.isClosed();
    }

    public static void wrong_construct_4() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        int p = s.getPort();
        //@ check p != -1;
    }

    public static void wrong_construct_5() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        int p = s.getPort();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a != null;
    }

    public static void wrong_construct_6() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        int p = s.getPort();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        s.close();
        //@ check !s.isClosed();
    }

    public static void wrong_construct_7() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket();
        int p = s.getPort();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        s.close();
        p = s.getLocalPort();
        //@ check p != -1;
    }

    public static void wrong_unbound_1() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(null);
        //@ check s.isBound();
    }

    public static void wrong_unbound_2() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(null);
        int p = s.getLocalPort();
        //@ check p != 0;
    }

    public static void wrong_unbound_3() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(null);
        int p = s.getLocalPort();
        s.bind(null);
        //@ check !s.isBound();
    }

    public static void wrong_connect_1(DatagramSocket s, InetAddress a) throws java.io.IOException {
        //@ assume !s.isClosed();
        s.connect(a, 5000);
        //@ check !s.isConnected();
    }

    public static void wrong_connect_2(DatagramSocket s, InetAddress a) throws java.io.IOException {
        //@ assume !s.isClosed();
        s.connect(a, 5000);
        /*@ nullable */ InetAddress b = s.getInetAddress();
        //@ check b == null;
    }

    public static void wrong_connect_3(DatagramSocket s, InetAddress a) throws java.io.IOException {
        //@ assume !s.isClosed();
        s.connect(a, 5000);
        /*@ nullable */ InetAddress b = s.getInetAddress();
        s.disconnect();
        //@ check s.isConnected();
    }

    public static void wrong_connect_4(DatagramSocket s, InetAddress a) throws java.io.IOException {
        //@ assume !s.isClosed();
        s.connect(a, 5000);
        /*@ nullable */ InetAddress b = s.getInetAddress();
        s.disconnect();
        //@ check s.isClosed();
    }

    public static void wrong_badPort() throws java.io.IOException {
        boolean thrown = false;
        try { new DatagramSocket(65536); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullAddress(DatagramSocket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null, 5); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_timeout_1(DatagramSocket s) throws java.io.IOException {
        s.setSoTimeout(1);
        int n = s.getSoTimeout();
        //@ check !(n >= 0);
    }

    public static void wrong_timeout_2(DatagramSocket s) throws java.io.IOException {
        s.setSoTimeout(1);
        int n = s.getSoTimeout();
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 10);
        boolean thrown = false;
        try { s.receive(p); } catch (IOException e) { thrown = true; }
        /*@ nullable */ InetAddress a = p.getAddress();
        //@ check b.length != 10;
    }

    public static void wrong_options_1(DatagramSocket s) throws java.io.IOException {
        s.setReuseAddress(true);
        s.setBroadcast(s.getBroadcast());
        s.setReceiveBufferSize(1000);
        s.setSendBufferSize(1000);
        s.setTrafficClass(0);
        DatagramSocket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check t != s;
    }

    public static void wrong_options_2(DatagramSocket s) throws java.io.IOException {
        s.setReuseAddress(true);
        s.setBroadcast(s.getBroadcast());
        s.setReceiveBufferSize(1000);
        s.setSendBufferSize(1000);
        s.setTrafficClass(0);
        DatagramSocket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check s.isClosed();
    }
}
