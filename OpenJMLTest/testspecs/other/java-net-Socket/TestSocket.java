import java.net.*;
import java.io.IOException;

public class TestSocket {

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
        wrong_construct_8();
        wrong_construct_9();
        wrong_construct_10();
        bind(new Socket());
        wrong_bind_1(new Socket());
        wrong_bind_2(new Socket());
        wrong_bind_3(new Socket());
        notConnected();
        wrong_notConnected_1();
        wrong_notConnected_2();
        wrong_badTimeout(new Socket());
        badTraffic(new Socket());
        wrong_badTraffic(new Socket());
        badSize(new Socket());
        wrong_badSize(new Socket());
        nullEndpoint(new Socket());
        wrong_nullEndpoint(new Socket());
        nullProxy();
        wrong_nullProxy();
        options(new Socket());
        wrong_options_1(new Socket());
        wrong_options_2(new Socket());
        wrong_options_3(new Socket());
        wrong_options_4(new Socket());
        wrong_options_5(new Socket());
        toAddress(InetAddress.getLoopbackAddress(), port());
        wrong_toAddress_1(InetAddress.getLoopbackAddress(), port());
        wrong_toAddress_2(InetAddress.getLoopbackAddress(), port());
        toHost(InetAddress.getLoopbackAddress().getHostAddress(), port());
        wrong_toHost_1(InetAddress.getLoopbackAddress().getHostAddress(), port());
        wrong_toHost_2(InetAddress.getLoopbackAddress().getHostAddress(), port());
        badPort(InetAddress.getLoopbackAddress());
        wrong_badPort(InetAddress.getLoopbackAddress());
        connectWithin(new Socket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), port()));
        wrong_connectWithin(new Socket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), port()));
        badConnect(new Socket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_badConnect(new Socket(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        shutdown(connected());
        wrong_shutdown_1(connected());
        wrong_shutdown_2(connected());
        settings(connected());
        wrong_settings_1(connected());
        wrong_settings_2(connected());
        optionValues(connected());
        wrong_optionValues_1(connected());
        wrong_optionValues_2(connected());
        oldBadPort(65536);
        toggleTcpNoDelay(new Socket(), true);
        toggleOOBInline(new Socket(), true);
        toggleKeepAlive(new Socket(), true);
        toggleReuseAddress(new Socket(), true);
        timeout(new Socket(), 7);
        badTimeout(new Socket());
        wrong_timeout(new Socket());
        badSendBufferSize(new Socket(), 0);
        wrong_sendBufferSize(new Socket(), 5000);
        badReceiveBufferSize(new Socket(), 0);
        wrong_receiveBufferSize(new Socket(), 5000);
        badTrafficClass(new Socket(), 256);
        wrong_trafficClass(new Socket(), 0);
        linger(new Socket(), 70000);
        badLinger(new Socket(), -1);
        wrong_linger(new Socket(), 70000);
        optionsOfClosed(new Socket(), new Socket());
        option(new Socket(), true);
        bindOther();
        System.out.println("DONE");
    }

    static class OtherAddress extends SocketAddress {
        //@ public normal_behavior
        //@ pure
        public OtherAddress() { super(); }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        factory();
        oldConstructors(null, 0);
    }

    // Calls the protected constructor
    abstract static class MySocket extends Socket {
        public MySocket(/*@ nullable */ SocketImpl i) throws SocketException {
            super(i);
            //@ check this != null;
        }
    }

    // The port of a new server
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static int port() throws IOException { return new ServerSocket(0, 5, InetAddress.getLoopbackAddress()).getLocalPort(); }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static Socket connected() throws IOException { return new Socket(InetAddress.getLoopbackAddress(), port()); }

    public static void construct() throws java.io.IOException {
        Socket s = new Socket();
        //@ check !s.isBound();
        //@ check !s.isConnected();
        //@ check !s.isClosed();
        //@ check !s.isInputShutdown();
        //@ check !s.isOutputShutdown();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a == null;
        int p = s.getPort(), q = s.getLocalPort();
        //@ check p == 0;
        //@ check q == -1;
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress();
        //@ check r == null;
        s.close();
        //@ check s.isClosed();
    }

    public static void bind(Socket s) throws java.io.IOException {
        s.bind(null);
        //@ check s.isBound();
        int q = s.getLocalPort();
        //@ check -1 <= q;
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r != null;
        s.close();
    }

    public static void notConnected() throws java.io.IOException {
        Socket s = new Socket();
        boolean thrown = false;
        try { s.getInputStream(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { s.getOutputStream(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badTraffic(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setTrafficClass(256); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setSendBufferSize(0); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullEndpoint(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullProxy() throws java.io.IOException {
        boolean thrown = false;
        try { new Socket((Proxy) null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void options(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        //@ check n >= -1;
        s.setSoTimeout(5);
        n = s.getSoTimeout();
        //@ check n >= 0;
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        Socket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check t == s;
        //@ check !s.isClosed();
        String x = s.toString();
        //@ check x != null;
    }

    public static void wrong_construct_1() throws java.io.IOException {
        Socket s = new Socket();
        //@ check s.isBound();
    }

    public static void wrong_construct_2() throws java.io.IOException {
        Socket s = new Socket();
        //@ check s.isConnected();
    }

    public static void wrong_construct_3() throws java.io.IOException {
        Socket s = new Socket();
        //@ check s.isClosed();
    }

    public static void wrong_construct_4() throws java.io.IOException {
        Socket s = new Socket();
        //@ check s.isInputShutdown();
    }

    public static void wrong_construct_5() throws java.io.IOException {
        Socket s = new Socket();
        //@ check s.isOutputShutdown();
    }

    public static void wrong_construct_6() throws java.io.IOException {
        Socket s = new Socket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a != null;
    }

    public static void wrong_construct_7() throws java.io.IOException {
        Socket s = new Socket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        int p = s.getPort(), q = s.getLocalPort();
        //@ check p != 0;
    }

    public static void wrong_construct_8() throws java.io.IOException {
        Socket s = new Socket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        int p = s.getPort(), q = s.getLocalPort();
        //@ check q != -1;
    }

    public static void wrong_construct_9() throws java.io.IOException {
        Socket s = new Socket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        int p = s.getPort(), q = s.getLocalPort();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress();
        //@ check r != null;
    }

    public static void wrong_construct_10() throws java.io.IOException {
        Socket s = new Socket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        int p = s.getPort(), q = s.getLocalPort();
        /*@ nullable */ SocketAddress r = s.getRemoteSocketAddress();
        s.close();
        //@ check !s.isClosed();
    }

    public static void wrong_bind_1(Socket s) throws java.io.IOException {
        s.bind(null);
        //@ check !s.isBound();
    }

    public static void wrong_bind_2(Socket s) throws java.io.IOException {
        s.bind(null);
        int q = s.getLocalPort();
        //@ check !(-1 <= q);
    }

    public static void wrong_bind_3(Socket s) throws java.io.IOException {
        s.bind(null);
        int q = s.getLocalPort();
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r == null;
    }

    public static void wrong_notConnected_1() throws java.io.IOException {
        Socket s = new Socket();
        boolean thrown = false;
        try { s.getInputStream(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_notConnected_2() throws java.io.IOException {
        Socket s = new Socket();
        boolean thrown = false;
        try { s.getInputStream(); } catch (IOException e) { thrown = true; }
        thrown = false;
        try { s.getOutputStream(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badTimeout(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badTraffic(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setTrafficClass(256); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSize(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setSendBufferSize(0); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullEndpoint(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(null); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullProxy() throws java.io.IOException {
        boolean thrown = false;
        try { new Socket((Proxy) null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_options_1(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        //@ check !(n >= -1);
    }

    public static void wrong_options_2(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        s.setSoTimeout(5);
        n = s.getSoTimeout();
        //@ check !(n >= 0);
    }

    public static void wrong_options_3(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        s.setSoTimeout(5);
        n = s.getSoTimeout();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        Socket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check t != s;
    }

    public static void wrong_options_4(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        s.setSoTimeout(5);
        n = s.getSoTimeout();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        Socket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        //@ check s.isClosed();
    }

    public static void wrong_options_5(Socket s) throws java.io.IOException {
        s.setTcpNoDelay(true);
        boolean b = s.getTcpNoDelay();
        s.setKeepAlive(b);
        s.setReuseAddress(b);
        s.setSoLinger(true, 3);
        int n = s.getSoLinger();
        s.setSoTimeout(5);
        n = s.getSoTimeout();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        Socket t = s.setOption(StandardSocketOptions.SO_SNDBUF, 1000);
        String x = s.toString();
        //@ check x == null;
    }

    public static void toAddress(InetAddress a, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(a, p);
        boolean b = s.isConnected();
        //@ check b;
        Socket t = new Socket(a, p, null, 0);
        b = t.isConnected();
        //@ check b;
    }

    public static void toHost(String h, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(h, p);
        boolean b = s.isConnected();
        //@ check b;
        Socket t = new Socket(h, p, null, 0);
        b = t.isConnected();
        //@ check b;
    }

    public static void badPort(InetAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { new Socket(a, 65536); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void connectWithin(Socket s, InetSocketAddress a) throws java.io.IOException {
        s.connect(a, 1000);
        boolean b = s.isConnected();
        //@ check b;
    }

    public static void badConnect(Socket s, InetSocketAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(a, -1); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void shutdown(Socket s) throws java.io.IOException {
        s.sendUrgentData(1);
        s.shutdownInput();
        boolean b = s.isInputShutdown();
        //@ check b;
        s.shutdownOutput();
        b = s.isOutputShutdown();
        //@ check b;
    }

    public static void settings(Socket s) throws java.io.IOException {
        s.setPerformancePreferences(1, 2, 3);
        s.setOOBInline(true);
        boolean a = s.getOOBInline(), b = s.getKeepAlive(), c = s.getReuseAddress();
        int n = s.getSendBufferSize(), t = s.getTrafficClass();
        //@ check !s.isClosed();
        InetAddress l = s.getLocalAddress();
        //@ check l != null;
        /*@ nullable */ java.nio.channels.SocketChannel h = s.getChannel();
    }

    public static void optionValues(Socket s) throws java.io.IOException {
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o != null;
        /*@ nullable */ Boolean b = s.getOption(StandardSocketOptions.SO_KEEPALIVE);
        //@ check !s.isClosed();
    }

    public static void wrong_toAddress_1(InetAddress a, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(a, p);
        boolean b = s.isConnected();
        //@ check !b;
    }

    public static void wrong_toAddress_2(InetAddress a, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(a, p);
        boolean b = s.isConnected();
        Socket t = new Socket(a, p, null, 0);
        b = t.isConnected();
        //@ check !b;
    }

    public static void wrong_toHost_1(String h, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(h, p);
        boolean b = s.isConnected();
        //@ check !b;
    }

    public static void wrong_toHost_2(String h, int p) throws java.io.IOException {
        //@ assume 0 <= p <= 65535;
        Socket s = new Socket(h, p);
        boolean b = s.isConnected();
        Socket t = new Socket(h, p, null, 0);
        b = t.isConnected();
        //@ check !b;
    }

    public static void wrong_badPort(InetAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { new Socket(a, 65536); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_connectWithin(Socket s, InetSocketAddress a) throws java.io.IOException {
        s.connect(a, 1000);
        boolean b = s.isConnected();
        //@ check !b;
    }

    public static void wrong_badConnect(Socket s, InetSocketAddress a) throws java.io.IOException {
        boolean thrown = false;
        try { s.connect(a, -1); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_shutdown_1(Socket s) throws java.io.IOException {
        s.sendUrgentData(1);
        s.shutdownInput();
        boolean b = s.isInputShutdown();
        //@ check !b;
    }

    public static void wrong_shutdown_2(Socket s) throws java.io.IOException {
        s.sendUrgentData(1);
        s.shutdownInput();
        boolean b = s.isInputShutdown();
        s.shutdownOutput();
        b = s.isOutputShutdown();
        //@ check !b;
    }

    public static void wrong_settings_1(Socket s) throws java.io.IOException {
        s.setPerformancePreferences(1, 2, 3);
        s.setOOBInline(true);
        boolean a = s.getOOBInline(), b = s.getKeepAlive(), c = s.getReuseAddress();
        int n = s.getSendBufferSize(), t = s.getTrafficClass();
        //@ check s.isClosed();
    }

    public static void wrong_settings_2(Socket s) throws java.io.IOException {
        s.setPerformancePreferences(1, 2, 3);
        s.setOOBInline(true);
        boolean a = s.getOOBInline(), b = s.getKeepAlive(), c = s.getReuseAddress();
        int n = s.getSendBufferSize(), t = s.getTrafficClass();
        InetAddress l = s.getLocalAddress();
        //@ check l == null;
    }

    public static void wrong_optionValues_1(Socket s) throws java.io.IOException {
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o == null;
    }

    public static void wrong_optionValues_2(Socket s) throws java.io.IOException {
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        /*@ nullable */ Boolean b = s.getOption(StandardSocketOptions.SO_KEEPALIVE);
        //@ check s.isClosed();
    }

    public static void factory() throws java.io.IOException {
        Socket.setSocketImplFactory(null);
    }

    public static void oldConstructors(InetAddress a, int port) throws java.io.IOException {
        if (port < 0 || port > 65535) return;
        Socket s = new Socket(a, port, true), t = new Socket("localhost", port, true);
        boolean b = s.isConnected(), c = t.isBound();
        //@ check b & c;
    }

    public static void oldBadPort(int port) throws java.io.IOException {
        if (0 <= port && port <= 65535) return;
        boolean t = false, u = false;
        InetAddress a = InetAddress.getLoopbackAddress();
        try { new Socket("localhost", port, true); } catch (IllegalArgumentException e) { t = true; }
        try { new Socket(a, port, true); } catch (IllegalArgumentException e) { u = true; }
        //@ check t & u;
    }

    public static void toggleTcpNoDelay(Socket s, boolean b) throws java.io.IOException {
        boolean x = s.getTcpNoDelay();
        s.setTcpNoDelay(!x);
        boolean y = s.getTcpNoDelay();
        s.setTcpNoDelay(b);
        boolean z = s.getTcpNoDelay(), w = s.getTcpNoDelay();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void toggleOOBInline(Socket s, boolean b) throws java.io.IOException {
        boolean x = s.getOOBInline();
        s.setOOBInline(!x);
        boolean y = s.getOOBInline();
        s.setOOBInline(b);
        boolean z = s.getOOBInline(), w = s.getOOBInline();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void toggleKeepAlive(Socket s, boolean b) throws java.io.IOException {
        boolean x = s.getKeepAlive();
        s.setKeepAlive(!x);
        boolean y = s.getKeepAlive();
        s.setKeepAlive(b);
        boolean z = s.getKeepAlive(), w = s.getKeepAlive();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void toggleReuseAddress(Socket s, boolean b) throws java.io.IOException {
        boolean x = s.getReuseAddress();
        s.setReuseAddress(!x);
        boolean y = s.getReuseAddress();
        s.setReuseAddress(b);
        boolean z = s.getReuseAddress(), w = s.getReuseAddress();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void timeout(Socket s, int n) throws java.io.IOException {
        int x = s.getSoTimeout();
        boolean t = false;
        try { s.setSoTimeout(n); } catch (IllegalArgumentException e) { t = true; }
        int y = s.getSoTimeout();
        //@ check t == (n < 0);
        //@ check n >= 0 ==> y == n;
        //@ check n != x & n >= 0 ==> y != x;
    }

    public static void badTimeout(Socket s) throws java.io.IOException {
        s.setSoTimeout(5);
        boolean t = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_timeout(Socket s) throws java.io.IOException {
        s.setSoTimeout(5);
        s.setSoTimeout(6);
        int n = s.getSoTimeout();
        //@ check n == 5;
    }

    public static void badSendBufferSize(Socket s, int n) throws java.io.IOException {
        if (n > 0) return;
        boolean t = false;
        try { s.setSendBufferSize(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_sendBufferSize(Socket s, int n) throws java.io.IOException {
        if (!(n > 0)) return;
        s.setSendBufferSize(n);
        int k = s.getSendBufferSize(); // only a hint
        //@ check k == n + 1;
    }

    public static void badReceiveBufferSize(Socket s, int n) throws java.io.IOException {
        if (n > 0) return;
        boolean t = false;
        try { s.setReceiveBufferSize(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_receiveBufferSize(Socket s, int n) throws java.io.IOException {
        if (!(n > 0)) return;
        s.setReceiveBufferSize(n);
        int k = s.getReceiveBufferSize(); // only a hint
        //@ check k == n + 1;
    }

    public static void badTrafficClass(Socket s, int n) throws java.io.IOException {
        if (0 <= n && n <= 255) return;
        boolean t = false;
        try { s.setTrafficClass(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_trafficClass(Socket s, int n) throws java.io.IOException {
        if (!(0 <= n && n <= 255)) return;
        s.setTrafficClass(n);
        int k = s.getTrafficClass(); // only a hint
        //@ check k == n + 1;
    }

    public static void linger(Socket s, int n) throws java.io.IOException {
        if (n < 0) return;
        s.setSoLinger(true, n);
        int x = s.getSoLinger();
        s.setSoLinger(false, -5);
        int y = s.getSoLinger();
        //@ check x == (n > 65535 ? 65535 : n) & y == -1;
    }

    public static void badLinger(Socket s, int n) throws java.io.IOException {
        if (n >= 0) return;
        boolean t = false;
        try { s.setSoLinger(true, n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_linger(Socket s, int n) throws java.io.IOException {
        if (n < 0) return;
        s.setSoLinger(true, n);
        int x = s.getSoLinger();
        //@ check x == n;
    }

    public static void optionsOfClosed(Socket s, Socket r) throws java.io.IOException {
        s.close();
        boolean a = false, b = false;
        try { s.setTcpNoDelay(true); } catch (SocketException e) { a = true; }
        r.close();
        try { r.getKeepAlive(); } catch (SocketException e) { b = true; }
        //@ check a & b;
    }

    public static void option(Socket s, boolean b) throws java.io.IOException {
        Socket t = s.setOption(StandardSocketOptions.SO_KEEPALIVE, b);
        /*@ nullable */ Boolean c = s.getOption(StandardSocketOptions.SO_KEEPALIVE);
        //@ check t == s;
    }

    public static void bindOther() throws java.io.IOException {
        Socket s = new Socket();
        boolean t = false;
        try { s.bind(new OtherAddress()); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }
}
