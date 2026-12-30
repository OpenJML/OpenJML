import java.nio.channels.*;
import java.nio.ByteBuffer;
import java.util.concurrent.*;

public class TestAsynchronousSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        badRead(AsynchronousSocketChannel.open(), java.nio.ByteBuffer.allocate(4).asReadOnlyBuffer());
        wrong_badRead(AsynchronousSocketChannel.open(), java.nio.ByteBuffer.allocate(4).asReadOnlyBuffer());
        options();
        wrong_options_1();
        wrong_options_2();
        shutdown(connected());
        wrong_shutdown_1(connected());
        wrong_shutdown_2(connected());
        connect(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        wrong_connect(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        connectHandler(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0), new Handler<Void>());
        wrong_connectHandler(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0), new Handler<Void>());
        readHandler(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        wrong_readHandler(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        writeHandler(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        wrong_writeHandler(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        scatter(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        wrong_scatter(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        gather(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        wrong_gather(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        badScatter(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        wrong_badScatter(connected(), new ByteBuffer[]{ ByteBuffer.allocate(2) }, new Handler<Long>());
        futures(connected(), ByteBuffer.allocate(4));
        attached(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        attachedRead(connected(), ByteBuffer.allocate(4), new Handler<Integer>());
        future(connected(), ByteBuffer.allocate(4));
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyAsynchronousSocketChannel extends AsynchronousSocketChannel {
        public MyAsynchronousSocketChannel(java.nio.channels.spi.AsynchronousChannelProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    static class Handler<V> implements CompletionHandler<V, String> {
        public Handler() { }
        public void completed(/*@ nullable */ V result, /*@ nullable */ String attachment) { }
        public void failed(Throwable exc, /*@ nullable */ String attachment) { }
    }

    // A channel connected to another one, which has sent it 4 bytes
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousSocketChannel connected() throws Exception {
        ServerSocketChannel s = ServerSocketChannel.open().bind(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        c.connect(s.getLocalAddress()).get();
        s.accept().write(ByteBuffer.wrap(new byte[4]));
        s.close();
        return c;
    }

    public static void open() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        //@ check c.isOpen();
        AsynchronousSocketChannel d = c.bind(null);
        //@ check d == c;
        c.close();
        //@ check !c.isOpen();
    }

    public static void badRead(AsynchronousSocketChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.isReadOnly();
        boolean thrown = false;
        try { c.read(b); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_open_1() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        //@ check !c.isOpen();
    }

    public static void wrong_open_2() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        AsynchronousSocketChannel d = c.bind(null);
        //@ check d != c;
    }

    public static void wrong_open_3() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        AsynchronousSocketChannel d = c.bind(null);
        c.close();
        //@ check c.isOpen();
    }

    public static void wrong_badRead(AsynchronousSocketChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.isReadOnly();
        boolean thrown = false;
        try { c.read(b); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void options() throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open(null);
        AsynchronousSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        //@ check d == c;
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress(), b = c.getRemoteAddress();
        java.nio.channels.spi.AsynchronousChannelProvider p = c.provider();
        //@ check p == c.provider();
        c.close();
    }

    public static void shutdown(AsynchronousSocketChannel c) throws Exception {
        AsynchronousSocketChannel d = c.shutdownInput();
        //@ check d == c;
        d = c.shutdownOutput();
        //@ check d == c;
    }

    public static void connect(java.net.SocketAddress a) throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        Future<Void> f = c.connect(a);
        //@ check f != null;
    }

    public static void connectHandler(java.net.SocketAddress a, Handler<Void> h) throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        c.connect(a, "a", h);
        //@ check h != null;
    }

    public static void readHandler(AsynchronousSocketChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, 1, TimeUnit.SECONDS, "a", h);
        //@ check h != null;
    }

    public static void writeHandler(AsynchronousSocketChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        c.write(b, 1, TimeUnit.SECONDS, "a", h);
        //@ check h != null;
    }

    public static void scatter(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        c.read(b, 0, b.length, 1, TimeUnit.SECONDS, "a", h);
        //@ check h != null;
    }

    public static void gather(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        c.write(b, 0, b.length, 1, TimeUnit.SECONDS, "a", h);
        //@ check h != null;
    }

    public static void badScatter(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        boolean thrown = false;
        try { c.read(b, 1, b.length, 1, TimeUnit.SECONDS, "a", h); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_options_1() throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open(null);
        AsynchronousSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        //@ check d != c;
    }

    public static void wrong_options_2() throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open(null);
        AsynchronousSocketChannel d = c.setOption(java.net.StandardSocketOptions.SO_KEEPALIVE, true);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress(), b = c.getRemoteAddress();
        java.nio.channels.spi.AsynchronousChannelProvider p = c.provider();
        //@ check p != c.provider();
    }

    public static void wrong_shutdown_1(AsynchronousSocketChannel c) throws Exception {
        AsynchronousSocketChannel d = c.shutdownInput();
        //@ check d != c;
    }

    public static void wrong_shutdown_2(AsynchronousSocketChannel c) throws Exception {
        AsynchronousSocketChannel d = c.shutdownInput();
        d = c.shutdownOutput();
        //@ check d != c;
    }

    public static void wrong_connect(java.net.SocketAddress a) throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        Future<Void> f = c.connect(a);
        //@ check f == null;
    }

    public static void wrong_connectHandler(java.net.SocketAddress a, Handler<Void> h) throws Exception {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        c.connect(a, "a", h);
        //@ check h == null;
    }

    public static void wrong_readHandler(AsynchronousSocketChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, 1, TimeUnit.SECONDS, "a", h);
        //@ check h == null;
    }

    public static void wrong_writeHandler(AsynchronousSocketChannel c, ByteBuffer b, Handler<Integer> h) throws Exception {
        c.write(b, 1, TimeUnit.SECONDS, "a", h);
        //@ check h == null;
    }

    public static void wrong_scatter(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        c.read(b, 0, b.length, 1, TimeUnit.SECONDS, "a", h);
        //@ check h == null;
    }

    public static void wrong_gather(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        c.write(b, 0, b.length, 1, TimeUnit.SECONDS, "a", h);
        //@ check h == null;
    }

    public static void wrong_badScatter(AsynchronousSocketChannel c, ByteBuffer[] b, Handler<Long> h) throws Exception {
        boolean thrown = false;
        try { c.read(b, 1, b.length, 1, TimeUnit.SECONDS, "a", h); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void futures(AsynchronousSocketChannel c, ByteBuffer b) throws Exception {
        java.util.concurrent.Future<Integer> w = c.write(b);
        //@ check w != null;
    }

    public static void attached(AsynchronousSocketChannel c, ByteBuffer b, CompletionHandler<Integer,String> h) throws Exception {
        c.write(b, null, h);
    }

    public static void attachedRead(AsynchronousSocketChannel c, ByteBuffer b, CompletionHandler<Integer,String> h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, null, h);
    }

    public static void future(AsynchronousSocketChannel c, ByteBuffer b) throws Exception {
        //@ assume !b.isReadOnly();
        java.util.concurrent.Future<Integer> r = c.read(b);
        //@ check r != null;
    }
}
