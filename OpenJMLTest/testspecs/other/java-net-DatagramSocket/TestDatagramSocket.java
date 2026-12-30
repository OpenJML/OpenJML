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
        wrong_timeout_1(new DatagramSocket());
        wrong_timeout_2(new DatagramSocket());
        options(new DatagramSocket());
        wrong_options_1(new DatagramSocket());
        wrong_options_2(new DatagramSocket());
        local(InetAddress.getLoopbackAddress());
        wrong_local_1(InetAddress.getLoopbackAddress());
        wrong_local_2(InetAddress.getLoopbackAddress());
        wrong_local_3(InetAddress.getLoopbackAddress());
        wrong_local_4(InetAddress.getLoopbackAddress());
        badPortAt(InetAddress.getLoopbackAddress());
        wrong_badPortAt(InetAddress.getLoopbackAddress());
        settings(new DatagramSocket());
        wrong_settings_1(new DatagramSocket());
        wrong_settings_2(new DatagramSocket());
        wrong_settings_3(new DatagramSocket());
        connectTo(new DatagramSocket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_connectTo_1(new DatagramSocket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_connectTo_2(new DatagramSocket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        badConnect(new DatagramSocket());
        wrong_badConnect(new DatagramSocket());
        send(new DatagramSocket(), new DatagramPacket(new byte[4], 4, InetAddress.getLoopbackAddress(), 9));
        wrong_send(new DatagramSocket(), new DatagramPacket(new byte[4], 4, InetAddress.getLoopbackAddress(), 9));
        toggleReuseAddress(new DatagramSocket(), true);
        toggleBroadcast(new DatagramSocket(), true);
        timeout(new DatagramSocket(), 7);
        badTimeout(new DatagramSocket());
        wrong_timeout(new DatagramSocket());
        badSendBufferSize(new DatagramSocket(), 0);
        wrong_sendBufferSize(new DatagramSocket(), 5000);
        badReceiveBufferSize(new DatagramSocket(), 0);
        wrong_receiveBufferSize(new DatagramSocket(), 5000);
        badTrafficClass(new DatagramSocket(), 256);
        wrong_trafficClass(new DatagramSocket(), 0);
        option(new DatagramSocket(), true);
        bindOther();
        System.out.println("DONE");
    }

    static class OtherAddress extends SocketAddress {
        //@ public normal_behavior
        //@ pure
        public OtherAddress() { super(); }
    }

    // Calls the protected constructor
    abstract static class MySocket extends DatagramSocket {
        public MySocket(DatagramSocketImpl i) {
            super(i);
            //@ check this != null;
        }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        factory();
        groups(null, null, null);
        wrong_groups_1(null, null, null);
        wrong_groups_2(null, null, null);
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

    public static void local(InetAddress a) throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(0, a);
        boolean b = s.isBound();
        //@ check b;
        /*@ nullable */ InetAddress l = s.getLocalAddress();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress(), m = s.getLocalSocketAddress();
        //@ check r == null;
        /*@ nullable */ java.nio.channels.DatagramChannel c = s.getChannel();
        s.close();
        l = s.getLocalAddress();
        //@ check l == null;
        m = s.getLocalSocketAddress();
        //@ check m == null;
    }

    public static void badPortAt(InetAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { new DatagramSocket(-1, a); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void settings(DatagramSocket s) throws java.io.IOException {
        int r = s.getReceiveBufferSize(), t = s.getSendBufferSize(), c = s.getTrafficClass();
        boolean b = s.getReuseAddress();
        //@ check !s.isClosed();
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o != null;
        /*@ nullable */ Integer i = s.getOption(StandardSocketOptions.SO_RCVBUF);
        //@ check !s.isClosed();
    }

    public static void connectTo(DatagramSocket s, InetSocketAddress a) throws java.io.IOException {
        s.connect(a);
        boolean b = s.isConnected();
        //@ check b;
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress();
        //@ check r != null;
    }

    public static void badConnect(DatagramSocket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void send(DatagramSocket s, DatagramPacket p) throws java.io.IOException {
        s.send(p);
        boolean b = s.isClosed();
        //@ check !b;
    }

    public static void groups(DatagramSocket s, SocketAddress a, NetworkInterface i) throws java.io.IOException {
        s.joinGroup(a, i);
        boolean b = s.isClosed();
        //@ check !b;
        s.leaveGroup(a, i);
        b = s.isClosed();
        //@ check !b;
    }

    public static void wrong_local_1(InetAddress a) throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(0, a);
        boolean b = s.isBound();
        //@ check !b;
    }

    public static void wrong_local_2(InetAddress a) throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(0, a);
        boolean b = s.isBound();
        /*@ nullable */ InetAddress l = s.getLocalAddress();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress(), m = s.getLocalSocketAddress();
        //@ check r != null;
    }

    public static void wrong_local_3(InetAddress a) throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(0, a);
        boolean b = s.isBound();
        /*@ nullable */ InetAddress l = s.getLocalAddress();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress(), m = s.getLocalSocketAddress();
        /*@ nullable */ java.nio.channels.DatagramChannel c = s.getChannel();
        s.close();
        l = s.getLocalAddress();
        //@ check l != null;
    }

    public static void wrong_local_4(InetAddress a) throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(0, a);
        boolean b = s.isBound();
        /*@ nullable */ InetAddress l = s.getLocalAddress();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress(), m = s.getLocalSocketAddress();
        /*@ nullable */ java.nio.channels.DatagramChannel c = s.getChannel();
        s.close();
        l = s.getLocalAddress();
        m = s.getLocalSocketAddress();
        //@ check m != null;
    }

    public static void wrong_badPortAt(InetAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { new DatagramSocket(-1, a); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_settings_1(DatagramSocket s) throws java.io.IOException {
        int r = s.getReceiveBufferSize(), t = s.getSendBufferSize(), c = s.getTrafficClass();
        boolean b = s.getReuseAddress();
        //@ check s.isClosed();
    }

    public static void wrong_settings_2(DatagramSocket s) throws java.io.IOException {
        int r = s.getReceiveBufferSize(), t = s.getSendBufferSize(), c = s.getTrafficClass();
        boolean b = s.getReuseAddress();
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o == null;
    }

    public static void wrong_settings_3(DatagramSocket s) throws java.io.IOException {
        int r = s.getReceiveBufferSize(), t = s.getSendBufferSize(), c = s.getTrafficClass();
        boolean b = s.getReuseAddress();
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        /*@ nullable */ Integer i = s.getOption(StandardSocketOptions.SO_RCVBUF);
        //@ check s.isClosed();
    }

    public static void wrong_connectTo_1(DatagramSocket s, InetSocketAddress a) throws java.io.IOException {
        s.connect(a);
        boolean b = s.isConnected();
        //@ check !b;
    }

    public static void wrong_connectTo_2(DatagramSocket s, InetSocketAddress a) throws java.io.IOException {
        s.connect(a);
        boolean b = s.isConnected();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress();
        //@ check r == null;
    }

    public static void wrong_badConnect(DatagramSocket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_send(DatagramSocket s, DatagramPacket p) throws java.io.IOException {
        s.send(p);
        boolean b = s.isClosed();
        //@ check b;
    }

    public static void wrong_groups_1(DatagramSocket s, SocketAddress a, NetworkInterface i) throws java.io.IOException {
        s.joinGroup(a, i);
        boolean b = s.isClosed();
        //@ check b;
    }

    public static void wrong_groups_2(DatagramSocket s, SocketAddress a, NetworkInterface i) throws java.io.IOException {
        s.joinGroup(a, i);
        boolean b = s.isClosed();
        s.leaveGroup(a, i);
        b = s.isClosed();
        //@ check b;
    }

    public static void factory() throws java.io.IOException {
        DatagramSocket.setDatagramSocketImplFactory(null);
    }

    public static void toggleReuseAddress(DatagramSocket s, boolean b) throws java.io.IOException {
        boolean x = s.getReuseAddress();
        s.setReuseAddress(!x);
        boolean y = s.getReuseAddress();
        s.setReuseAddress(b);
        boolean z = s.getReuseAddress(), w = s.getReuseAddress();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void toggleBroadcast(DatagramSocket s, boolean b) throws java.io.IOException {
        boolean x = s.getBroadcast();
        s.setBroadcast(!x);
        boolean y = s.getBroadcast();
        s.setBroadcast(b);
        boolean z = s.getBroadcast(), w = s.getBroadcast();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void timeout(DatagramSocket s, int n) throws java.io.IOException {
        int x = s.getSoTimeout();
        boolean t = false;
        try { s.setSoTimeout(n); } catch (IllegalArgumentException e) { t = true; }
        int y = s.getSoTimeout();
        //@ check t == (n < 0);
        //@ check n >= 0 ==> y == n;
        //@ check n != x & n >= 0 ==> y != x;
    }

    public static void badTimeout(DatagramSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        boolean t = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_timeout(DatagramSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        s.setSoTimeout(6);
        int n = s.getSoTimeout();
        //@ check n == 5;
    }

    public static void badSendBufferSize(DatagramSocket s, int n) throws java.io.IOException {
        if (n > 0) return;
        boolean t = false;
        try { s.setSendBufferSize(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_sendBufferSize(DatagramSocket s, int n) throws java.io.IOException {
        if (!(n > 0)) return;
        s.setSendBufferSize(n);
        int k = s.getSendBufferSize(); // only a hint
        //@ check k == n + 1;
    }

    public static void badReceiveBufferSize(DatagramSocket s, int n) throws java.io.IOException {
        if (n > 0) return;
        boolean t = false;
        try { s.setReceiveBufferSize(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_receiveBufferSize(DatagramSocket s, int n) throws java.io.IOException {
        if (!(n > 0)) return;
        s.setReceiveBufferSize(n);
        int k = s.getReceiveBufferSize(); // only a hint
        //@ check k == n + 1;
    }

    public static void badTrafficClass(DatagramSocket s, int n) throws java.io.IOException {
        if (0 <= n && n <= 255) return;
        boolean t = false;
        try { s.setTrafficClass(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_trafficClass(DatagramSocket s, int n) throws java.io.IOException {
        if (!(0 <= n && n <= 255)) return;
        s.setTrafficClass(n);
        int k = s.getTrafficClass(); // only a hint
        //@ check k == n + 1;
    }

    public static void option(DatagramSocket s, boolean b) throws java.io.IOException {
        DatagramSocket t = s.setOption(StandardSocketOptions.SO_BROADCAST, b);
        /*@ nullable */ Boolean c = s.getOption(StandardSocketOptions.SO_BROADCAST);
        //@ check t == s;
    }

    public static void bindOther() throws java.io.IOException {
        DatagramSocket s = new DatagramSocket(null);
        boolean t = false;
        try { s.bind(new OtherAddress()); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }
}
