import java.nio.channels.*;

public class TestServerSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        accept(ServerSocketChannel.open());
        options();
        wrong_options_1();
        wrong_options_2();
        wrong_options_3();
        wrong_acceptNonblocking(ServerSocketChannel.open());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyServerSocketChannel extends ServerSocketChannel {
        public MyServerSocketChannel(java.nio.channels.spi.SelectorProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    public static void open() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        //@ check o & b;
        int v = c.validOps();
        //@ check v == SelectionKey.OP_ACCEPT;
        c.close();
        o = c.isOpen();
        //@ check !o;
    }

    public static void accept(ServerSocketChannel c) throws java.io.IOException {
        c.bind(null);
        c.configureBlocking(false);
        /*@ nullable */ SocketChannel s = c.accept();
        if (s != null) {
            boolean b = s.isBlocking();
            //@ check b;
        }
    }

    public static void wrong_open_1() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        //@ check !(o & b);
    }

    public static void wrong_open_2() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        int v = c.validOps();
        //@ check v != SelectionKey.OP_ACCEPT;
    }

    public static void wrong_open_3() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        int v = c.validOps();
        c.close();
        o = c.isOpen();
        //@ check o;
    }

    public static void options() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open(java.net.StandardProtocolFamily.INET);
        ServerSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d == c;
        d = c.bind(null, 5);
        //@ check d == c;
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.net.ServerSocket s = c.socket();
        //@ check s == c.socket();
        c.close();
    }

    public static void wrong_options_1() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open(java.net.StandardProtocolFamily.INET);
        ServerSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d != c;
    }

    public static void wrong_options_2() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open(java.net.StandardProtocolFamily.INET);
        ServerSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        d = c.bind(null, 5);
        //@ check d != c;
    }

    public static void wrong_options_3() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open(java.net.StandardProtocolFamily.INET);
        ServerSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        d = c.bind(null, 5);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.net.ServerSocket s = c.socket();
        //@ check s != c.socket();
    }

    public static void wrong_acceptNonblocking(ServerSocketChannel c) throws java.io.IOException {
        c.bind(null);
        c.configureBlocking(false);
        /*@ nullable */ SocketChannel s = c.accept();
        //@ check s != null;
    }
}
