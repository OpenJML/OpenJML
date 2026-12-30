import java.nio.channels.*;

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
        System.out.println("DONE");
    }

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
}
