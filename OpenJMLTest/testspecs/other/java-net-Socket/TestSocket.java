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
        badTimeout(new Socket());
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
        System.out.println("DONE");
    }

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

    public static void badTimeout(Socket s) throws java.io.IOException {
        boolean thrown = false;
        try { s.setSoTimeout(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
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
}
