import java.nio.channels.*;
import java.nio.ByteBuffer;

public class TestSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        blocking(SocketChannel.open());
        wrong_blocking_1(SocketChannel.open());
        wrong_blocking_2(SocketChannel.open());
        register((SocketChannel)SocketChannel.open().configureBlocking(false), Selector.open());
        wrong_register_1((SocketChannel)SocketChannel.open().configureBlocking(false), Selector.open());
        wrong_register_2((SocketChannel)SocketChannel.open().configureBlocking(false), Selector.open());
        options();
        wrong_options_1();
        wrong_options_2();
        wrong_options_3();
        connect(server());
        wrong_connect_1(server());
        wrong_connect_2(server());
        wrong_connect_3(server());
        finish((SocketChannel)SocketChannel.open().configureBlocking(false), server());
        wrong_finish((SocketChannel)SocketChannel.open().configureBlocking(false), server());
        shutdown(connected());
        wrong_shutdown_1(connected());
        wrong_shutdown_2(connected());
        transfer(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        wrong_transfer_1(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        wrong_transfer_2(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        transferPart(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        wrong_transferPart_1(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        wrong_transferPart_2(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1), ByteBuffer.allocate(1) });
        badTransfer(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1) });
        wrong_badTransfer(connected(), new ByteBuffer[]{ ByteBuffer.allocate(1) });
        badReadRange(new java.nio.ByteBuffer[]{ java.nio.ByteBuffer.allocate(1) }, 1, 1);
        writeRead(connected(), ByteBuffer.allocate(3));
        noRead(connected(), ByteBuffer.allocate(0));
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MySocketChannel extends SocketChannel {
        public MySocketChannel(java.nio.channels.spi.SelectorProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    // A channel connected to another one, which has sent it 4 bytes
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static SocketChannel connected() throws java.io.IOException {
        ServerSocketChannel s = ServerSocketChannel.open().bind(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        SocketChannel c = SocketChannel.open(s.getLocalAddress());
        s.accept().write(ByteBuffer.wrap(new byte[4]));
        s.close();
        return c;
    }

    // The address of a server
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static java.net.SocketAddress server() throws java.io.IOException { return ServerSocketChannel.open().bind(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0)).getLocalAddress(); }

    public static void open() throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean b = c.isConnected(), o = c.isOpen(), k = c.isBlocking();
        //@ check !b & o & k;
        int v = c.validOps();
        //@ check v == SelectionKey.OP_READ + SelectionKey.OP_WRITE + SelectionKey.OP_CONNECT;
        c.close();
        o = c.isOpen();
        //@ check !o;
    }

    public static void blocking(SocketChannel c) throws java.io.IOException {
        SelectableChannel s = c.configureBlocking(false);
        //@ check s == c;
        boolean b = c.isBlocking();
        //@ check !b;
    }

    public static void register(SocketChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_CONNECT, "a");
        //@ check k.channel() == c & k.selector() == s;
        /*@ nullable */ Object a = k.attachment();
        //@ check a == "a";
    }

    public static void wrong_open_1() throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean b = c.isConnected(), o = c.isOpen(), k = c.isBlocking();
        //@ check !(!b & o & k);
    }

    public static void wrong_open_2() throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean b = c.isConnected(), o = c.isOpen(), k = c.isBlocking();
        int v = c.validOps();
        //@ check !(v == SelectionKey.OP_READ + SelectionKey.OP_WRITE + SelectionKey.OP_CONNECT);
    }

    public static void wrong_open_3() throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean b = c.isConnected(), o = c.isOpen(), k = c.isBlocking();
        int v = c.validOps();
        c.close();
        o = c.isOpen();
        //@ check o;
    }

    public static void wrong_blocking_1(SocketChannel c) throws java.io.IOException {
        SelectableChannel s = c.configureBlocking(false);
        //@ check s != c;
    }

    public static void wrong_blocking_2(SocketChannel c) throws java.io.IOException {
        SelectableChannel s = c.configureBlocking(false);
        boolean b = c.isBlocking();
        //@ check b;
    }

    public static void wrong_register_1(SocketChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_CONNECT, "a");
        //@ check !(k.channel() == c & k.selector() == s);
    }

    public static void wrong_register_2(SocketChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_CONNECT, "a");
        /*@ nullable */ Object a = k.attachment();
        //@ check a != "a";
    }

    public static void options() throws java.io.IOException {
        SocketChannel c = SocketChannel.open(java.net.StandardProtocolFamily.INET);
        SocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        //@ check d == c;
        d = c.bind(null);
        //@ check d == c;
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress(), b = c.getRemoteAddress();
        java.net.Socket s = c.socket();
        //@ check s == c.socket();
        c.close();
    }

    public static void connect(java.net.SocketAddress a) throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean p = c.isConnectionPending();
        //@ check !p;
        boolean b = c.connect(a);
        //@ check b == c.isConnected();
        SocketChannel d = SocketChannel.open(a);
        b = d.isConnected();
        //@ check b;
    }

    public static void finish(SocketChannel c, java.net.SocketAddress a) throws java.io.IOException {
        if (c.connect(a)) return;
        boolean b = c.finishConnect();
        //@ check b == c.isConnected();
    }

    public static void shutdown(SocketChannel c) throws java.io.IOException {
        SocketChannel d = c.shutdownInput();
        //@ check d == c;
        d = c.shutdownOutput();
        //@ check d == c;
    }

    public static void transfer(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check n >= -1;
        n = c.write(b);
        //@ check n >= 0;
    }

    public static void transferPart(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        //@ check n >= -1;
        n = c.write(b, 0, b.length);
        //@ check n >= 0;
    }

    public static void badTransfer(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_options_1() throws java.io.IOException {
        SocketChannel c = SocketChannel.open(java.net.StandardProtocolFamily.INET);
        SocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        //@ check d != c;
    }

    public static void wrong_options_2() throws java.io.IOException {
        SocketChannel c = SocketChannel.open(java.net.StandardProtocolFamily.INET);
        SocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        d = c.bind(null);
        //@ check d != c;
    }

    public static void wrong_options_3() throws java.io.IOException {
        SocketChannel c = SocketChannel.open(java.net.StandardProtocolFamily.INET);
        SocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        d = c.bind(null);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress(), b = c.getRemoteAddress();
        java.net.Socket s = c.socket();
        //@ check s != c.socket();
    }

    public static void wrong_connect_1(java.net.SocketAddress a) throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean p = c.isConnectionPending();
        //@ check p;
    }

    public static void wrong_connect_2(java.net.SocketAddress a) throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean p = c.isConnectionPending();
        boolean b = c.connect(a);
        //@ check b != c.isConnected();
    }

    public static void wrong_connect_3(java.net.SocketAddress a) throws java.io.IOException {
        SocketChannel c = SocketChannel.open();
        boolean p = c.isConnectionPending();
        boolean b = c.connect(a);
        SocketChannel d = SocketChannel.open(a);
        b = d.isConnected();
        //@ check !b;
    }

    public static void wrong_finish(SocketChannel c, java.net.SocketAddress a) throws java.io.IOException {
        if (c.connect(a)) return;
        boolean b = c.finishConnect();
        //@ check b != c.isConnected();
    }

    public static void wrong_shutdown_1(SocketChannel c) throws java.io.IOException {
        SocketChannel d = c.shutdownInput();
        //@ check d != c;
    }

    public static void wrong_shutdown_2(SocketChannel c) throws java.io.IOException {
        SocketChannel d = c.shutdownInput();
        d = c.shutdownOutput();
        //@ check d != c;
    }

    public static void wrong_transfer_1(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check !(n >= -1);
    }

    public static void wrong_transfer_2(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        n = c.write(b);
        //@ check !(n >= 0);
    }

    public static void wrong_transferPart_1(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        //@ check !(n >= -1);
    }

    public static void wrong_transferPart_2(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        n = c.write(b, 0, b.length);
        //@ check !(n >= 0);
    }

    public static void wrong_badTransfer(SocketChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void badReadRange(java.nio.ByteBuffer[] b, int o, int n) throws java.io.IOException {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        SocketChannel c = SocketChannel.open();
        boolean t = false;
        try { long l = c.read(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void writeRead(SocketChannel c, ByteBuffer b) throws java.io.IOException {
        int p = b.position(), n = b.remaining();
        int w = c.write(b);
        //@ check 0 <= w <= n & b.position() == p + w;
    }

    public static void noRead(SocketChannel c, ByteBuffer d) throws java.io.IOException {
        //@ assume !d.isReadOnly();
        int q = d.position(), m = d.remaining();
        int r = c.read(d);
        //@ check -1 <= r <= m & d.position() == q + (r == -1 ? 0 : r);
    }
}
