import java.nio.channels.*;

public class TestAsynchronousServerSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        bindAny();
        wrong_bindAny_1();
        wrong_bindAny_2();
        wrong_bindAny_3();
        accept(AsynchronousServerSocketChannel.open().bind(null));
        wrong_accept(AsynchronousServerSocketChannel.open().bind(null));
        acceptHandler(AsynchronousServerSocketChannel.open().bind(null), new Handler());
        wrong_acceptHandler(AsynchronousServerSocketChannel.open().bind(null), new Handler());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyAsynchronousServerSocketChannel extends AsynchronousServerSocketChannel {
        public MyAsynchronousServerSocketChannel(java.nio.channels.spi.AsynchronousChannelProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    static class Handler implements CompletionHandler<AsynchronousSocketChannel, String> {
        public Handler() { }
        public void completed(/*@ nullable */ AsynchronousSocketChannel result, /*@ nullable */ String attachment) { }
        public void failed(Throwable exc, /*@ nullable */ String attachment) { }
    }

    public static void open() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open();
        //@ check c.isOpen();
        AsynchronousServerSocketChannel d = c.bind(null, 5);
        //@ check d == c;
        c.close();
        //@ check !c.isOpen();
    }

    public static void wrong_open_1() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open();
        //@ check !c.isOpen();
    }

    public static void wrong_open_2() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open();
        AsynchronousServerSocketChannel d = c.bind(null, 5);
        //@ check d != c;
    }

    public static void wrong_open_3() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open();
        AsynchronousServerSocketChannel d = c.bind(null, 5);
        c.close();
        //@ check c.isOpen();
    }

    public static void bindAny() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open(null);
        AsynchronousServerSocketChannel d = c.bind(null);
        //@ check d == c;
        d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d == c;
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.nio.channels.spi.AsynchronousChannelProvider p = c.provider();
        //@ check p == c.provider();
        c.close();
    }

    public static void accept(AsynchronousServerSocketChannel c) throws java.io.IOException {
        java.util.concurrent.Future<AsynchronousSocketChannel> f = c.accept();
        //@ check f != null;
        c.close();
    }

    public static void acceptHandler(AsynchronousServerSocketChannel c, Handler h) throws java.io.IOException {
        c.accept("a", h);
        //@ check h != null;
    }

    public static void wrong_bindAny_1() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open(null);
        AsynchronousServerSocketChannel d = c.bind(null);
        //@ check d != c;
    }

    public static void wrong_bindAny_2() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open(null);
        AsynchronousServerSocketChannel d = c.bind(null);
        d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d != c;
    }

    public static void wrong_bindAny_3() throws java.io.IOException {
        AsynchronousServerSocketChannel c = AsynchronousServerSocketChannel.open(null);
        AsynchronousServerSocketChannel d = c.bind(null);
        d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.nio.channels.spi.AsynchronousChannelProvider p = c.provider();
        //@ check p != c.provider();
    }

    public static void wrong_accept(AsynchronousServerSocketChannel c) throws java.io.IOException {
        java.util.concurrent.Future<AsynchronousSocketChannel> f = c.accept();
        //@ check f == null;
        c.close();
    }

    public static void wrong_acceptHandler(AsynchronousServerSocketChannel c, Handler h) throws java.io.IOException {
        c.accept("a", h);
        //@ check h == null;
    }
}
