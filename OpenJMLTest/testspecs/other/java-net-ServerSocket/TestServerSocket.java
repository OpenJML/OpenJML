import java.net.*;
import java.io.IOException;

public class TestServerSocket {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        wrong_construct_5();
        wrong_construct_6();
        bound();
        wrong_bound_1();
        wrong_bound_2();
        wrong_bound_3();
        bind(new ServerSocket());
        wrong_bind(new ServerSocket());
        badPort();
        wrong_badPort();
        wrong_badTimeout(new ServerSocket());
        unbound();
        wrong_unbound();
        options(new ServerSocket());
        wrong_options_1(new ServerSocket());
        wrong_options_2(new ServerSocket());
        wrong_options_3(new ServerSocket());
        local(InetAddress.getLoopbackAddress());
        wrong_local_1(InetAddress.getLoopbackAddress());
        wrong_local_2(InetAddress.getLoopbackAddress());
        bindBacklog(new ServerSocket());
        wrong_bindBacklog(new ServerSocket());
        settings(new ServerSocket());
        wrong_settings_1(new ServerSocket());
        wrong_settings_2(new ServerSocket());
        wrong_settings_3(new ServerSocket());
        toggleReuseAddress(new ServerSocket(), true);
        timeout(new ServerSocket(), 7);
        badTimeout(new ServerSocket());
        wrong_timeout(new ServerSocket());
        badReceiveBufferSize(new ServerSocket(), 0);
        wrong_receiveBufferSize(new ServerSocket(), 5000);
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
    }

    // Calls the protected members
    abstract static class MySocket extends ServerSocket {
        public MySocket(SocketImpl i) {
            super(i);
            //@ check this != null;
        }

        public void take(Socket s) throws IOException { implAccept(s); }
    }

    public static void construct() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        //@ check !s.isBound();
        //@ check !s.isClosed();
        //@ check s.getLocalPort() == -1;
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a == null;
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r == null;
        s.close();
        //@ check s.isClosed();
    }

    public static void bound() throws java.io.IOException {
        ServerSocket s = new ServerSocket(0);
        //@ check s.isBound();
        //@ check s.getLocalPort() <= 65535;
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r != null;
        s.close();
    }

    public static void bind(ServerSocket s) throws java.io.IOException {
        s.bind(null);
        //@ check s.isBound();
        s.close();
    }

    public static void badPort() throws java.io.IOException {
        boolean thrown = false;
        try { new ServerSocket(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void unbound() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        boolean thrown = false;
        try { s.accept(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void options(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        int n = s.getSoTimeout();
        //@ check n >= 0;
        s.setReuseAddress(true);
        boolean b = s.getReuseAddress();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        //@ check !s.isClosed();
        String x = s.toString();
        //@ check x != null;
    }

    public static void wrong_construct_1() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        //@ check s.isBound();
    }

    public static void wrong_construct_2() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        //@ check s.isClosed();
    }

    public static void wrong_construct_3() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        //@ check s.getLocalPort() != -1;
    }

    public static void wrong_construct_4() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        //@ check a != null;
    }

    public static void wrong_construct_5() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r != null;
    }

    public static void wrong_construct_6() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        /*@ nullable */ InetAddress a = s.getInetAddress();
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        s.close();
        //@ check !s.isClosed();
    }

    public static void wrong_bound_1() throws java.io.IOException {
        ServerSocket s = new ServerSocket(0);
        //@ check !s.isBound();
    }

    public static void wrong_bound_2() throws java.io.IOException {
        ServerSocket s = new ServerSocket(0);
        //@ check !(s.getLocalPort() <= 65535);
    }

    public static void wrong_bound_3() throws java.io.IOException {
        ServerSocket s = new ServerSocket(0);
        /*@ nullable */ SocketAddress r = s.getLocalSocketAddress();
        //@ check r == null;
    }

    public static void wrong_bind(ServerSocket s) throws java.io.IOException {
        s.bind(null);
        //@ check !s.isBound();
        s.close();
    }

    public static void wrong_badPort() throws java.io.IOException {
        boolean thrown = false;
        try { new ServerSocket(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badTimeout(ServerSocket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_unbound() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        boolean thrown = false;
        try { s.accept(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_options_1(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        int n = s.getSoTimeout();
        //@ check !(n >= 0);
    }

    public static void wrong_options_2(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        int n = s.getSoTimeout();
        s.setReuseAddress(true);
        boolean b = s.getReuseAddress();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        //@ check s.isClosed();
    }

    public static void wrong_options_3(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        int n = s.getSoTimeout();
        s.setReuseAddress(true);
        boolean b = s.getReuseAddress();
        s.setReceiveBufferSize(1000);
        n = s.getReceiveBufferSize();
        String x = s.toString();
        //@ check x == null;
    }

    public static void local(InetAddress a) throws java.io.IOException {
        ServerSocket s = new ServerSocket(0, 5), t = new ServerSocket(0, 5, a);
        boolean b = s.isBound(), c = t.isBound();
        //@ check b;
        //@ check c;
        /*@ nullable */ java.nio.channels.ServerSocketChannel h = s.getChannel();
        s.close();
        t.close();
    }

    public static void bindBacklog(ServerSocket s) throws java.io.IOException {
        s.setPerformancePreferences(1, 2, 3);
        s.bind(null, 5);
        boolean b = s.isBound();
        //@ check b;
        s.close();
    }

    public static void settings(ServerSocket s) throws java.io.IOException {
        ServerSocket t = s.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        //@ check t == s;
        /*@ nullable */ Boolean b = s.getOption(StandardSocketOptions.SO_REUSEADDR);
        //@ check !s.isClosed();
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o != null;
    }

    public static void wrong_local_1(InetAddress a) throws java.io.IOException {
        ServerSocket s = new ServerSocket(0, 5), t = new ServerSocket(0, 5, a);
        boolean b = s.isBound(), c = t.isBound();
        //@ check !b;
    }

    public static void wrong_local_2(InetAddress a) throws java.io.IOException {
        ServerSocket s = new ServerSocket(0, 5), t = new ServerSocket(0, 5, a);
        boolean b = s.isBound(), c = t.isBound();
        //@ check !c;
    }

    public static void wrong_bindBacklog(ServerSocket s) throws java.io.IOException {
        s.setPerformancePreferences(1, 2, 3);
        s.bind(null, 5);
        boolean b = s.isBound();
        //@ check !b;
        s.close();
    }

    public static void wrong_settings_1(ServerSocket s) throws java.io.IOException {
        ServerSocket t = s.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        //@ check t != s;
    }

    public static void wrong_settings_2(ServerSocket s) throws java.io.IOException {
        ServerSocket t = s.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        /*@ nullable */ Boolean b = s.getOption(StandardSocketOptions.SO_REUSEADDR);
        //@ check s.isClosed();
    }

    public static void wrong_settings_3(ServerSocket s) throws java.io.IOException {
        ServerSocket t = s.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        /*@ nullable */ Boolean b = s.getOption(StandardSocketOptions.SO_REUSEADDR);
        java.util.Set<SocketOption<?>> o = s.supportedOptions();
        //@ check o == null;
    }

    public static void factory() throws java.io.IOException {
        ServerSocket.setSocketFactory(null);
    }

    public static void toggleReuseAddress(ServerSocket s, boolean b) throws java.io.IOException {
        boolean x = s.getReuseAddress();
        s.setReuseAddress(!x);
        boolean y = s.getReuseAddress();
        s.setReuseAddress(b);
        boolean z = s.getReuseAddress(), w = s.getReuseAddress();
        //@ check y == !x;
        //@ check z == b & w == z;
    }

    public static void timeout(ServerSocket s, int n) throws java.io.IOException {
        int x = s.getSoTimeout();
        boolean t = false;
        try { s.setSoTimeout(n); } catch (IllegalArgumentException e) { t = true; }
        int y = s.getSoTimeout();
        //@ check t == (n < 0);
        //@ check n >= 0 ==> y == n;
        //@ check n != x & n >= 0 ==> y != x;
    }

    public static void badTimeout(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        boolean t = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_timeout(ServerSocket s) throws java.io.IOException {
        s.setSoTimeout(5);
        s.setSoTimeout(6);
        int n = s.getSoTimeout();
        //@ check n == 5;
    }

    public static void badReceiveBufferSize(ServerSocket s, int n) throws java.io.IOException {
        if (n > 0) return;
        boolean t = false;
        try { s.setReceiveBufferSize(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void wrong_receiveBufferSize(ServerSocket s, int n) throws java.io.IOException {
        if (!(n > 0)) return;
        s.setReceiveBufferSize(n);
        int k = s.getReceiveBufferSize(); // only a hint
        //@ check k == n + 1;
    }

    public static void bindOther() throws java.io.IOException {
        ServerSocket s = new ServerSocket();
        boolean t0 = false;
        try { s.bind(new OtherAddress()); } catch (IllegalArgumentException e) { t0 = true; }
        boolean t1 = false;
        try { s.bind(new OtherAddress(), 5); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t0 & t1;
    }
}
