import java.nio.channels.*;

public class TestSelectableChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        blocking(SocketChannel.open());
        wrong_blocking_1(SocketChannel.open());
        wrong_blocking_2(SocketChannel.open());
        query(channel());
        wrong_query_1(channel());
        wrong_query_2(channel());
        wrong_query_3(channel());
        register(channel(), Selector.open());
        wrong_register_1(channel(), Selector.open());
        wrong_register_2(channel(), Selector.open());
        registerWith(channel(), Selector.open());
        wrong_registerWith_1(channel(), Selector.open());
        wrong_registerWith_2(channel(), Selector.open());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MySelectableChannel extends SelectableChannel {
        public MySelectableChannel() {
            super();
            //@ check this != null;
        }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static SelectableChannel channel() throws java.io.IOException { return Pipe.open().source().configureBlocking(false); }

    public static void blocking(SelectableChannel c) throws java.io.IOException {
        SelectableChannel d = c.configureBlocking(false);
        boolean b = c.isBlocking();
        //@ check d == c & !b;
        d = c.configureBlocking(true);
        b = c.isBlocking();
        //@ check b;
    }

    public static void wrong_blocking_1(SelectableChannel c) throws java.io.IOException {
        SelectableChannel d = c.configureBlocking(false);
        boolean b = c.isBlocking();
        //@ check !(d == c & !b);
    }

    public static void wrong_blocking_2(SelectableChannel c) throws java.io.IOException {
        SelectableChannel d = c.configureBlocking(false);
        boolean b = c.isBlocking();
        d = c.configureBlocking(true);
        b = c.isBlocking();
        //@ check !b;
    }

    public static void query(SelectableChannel c) throws java.io.IOException {
        Object k = c.blockingLock();
        //@ check k == c.blockingLock();
        java.nio.channels.spi.SelectorProvider p = c.provider();
        //@ check p == c.provider();
        int n = c.validOps();
        //@ check n > 0;
        boolean b = c.isRegistered();
    }

    public static void register(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ);
        /*@ nullable */ Object a = k.attachment();
        //@ check a == null;
        //@ check k.channel() == c;
        /*@ nullable */ SelectionKey m = c.keyFor(s);
    }

    public static void registerWith(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ, "a");
        /*@ nullable */ Object a = k.attachment();
        //@ check a == "a";
        //@ check k.selector() == s;
    }

    public static void wrong_query_1(SelectableChannel c) throws java.io.IOException {
        Object k = c.blockingLock();
        //@ check k != c.blockingLock();
    }

    public static void wrong_query_2(SelectableChannel c) throws java.io.IOException {
        Object k = c.blockingLock();
        java.nio.channels.spi.SelectorProvider p = c.provider();
        //@ check p != c.provider();
    }

    public static void wrong_query_3(SelectableChannel c) throws java.io.IOException {
        Object k = c.blockingLock();
        java.nio.channels.spi.SelectorProvider p = c.provider();
        int n = c.validOps();
        //@ check !(n > 0);
    }

    public static void wrong_register_1(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ);
        /*@ nullable */ Object a = k.attachment();
        //@ check a != null;
    }

    public static void wrong_register_2(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ);
        /*@ nullable */ Object a = k.attachment();
        //@ check k.channel() != c;
    }

    public static void wrong_registerWith_1(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ, "a");
        /*@ nullable */ Object a = k.attachment();
        //@ check a != "a";
    }

    public static void wrong_registerWith_2(SelectableChannel c, Selector s) throws java.io.IOException {
        SelectionKey k = c.register(s, SelectionKey.OP_READ, "a");
        /*@ nullable */ Object a = k.attachment();
        //@ check k.selector() != s;
    }
}
