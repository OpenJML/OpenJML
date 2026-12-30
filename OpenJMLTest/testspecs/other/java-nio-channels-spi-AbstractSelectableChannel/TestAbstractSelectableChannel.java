import java.io.IOException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SocketChannel;
import java.nio.channels.spi.AbstractSelectableChannel;
import java.nio.channels.*;

// Tests AbstractSelectableChannel.configureBlocking (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestAbstractSelectableChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        result();
        wrong_configureBlocking();
        mode();
        getters();
        wrong_mode();
        wrong_isRegistered();
        key(SocketChannel.open(), Selector.open());
        wrong_key(SocketChannel.open(), Selector.open());
        register((AbstractSelectableChannel)SocketChannel.open().configureBlocking(false), Selector.open());
        System.out.println("DONE");
    }

    // Calls the protected members
    abstract static class MyChannel extends AbstractSelectableChannel {
        public MyChannel(java.nio.channels.spi.SelectorProvider p) {
            super(p);
            //@ check provider() == p;
        }

        public void callAll() throws java.io.IOException {
            implConfigureBlocking(true);
            implCloseSelectableChannel();
            implCloseChannel();
        }
    }

    public static void result() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        SelectableChannel r = c.configureBlocking(false);
        //@ check r == c;
        c.close();
    }

    public static void wrong_configureBlocking() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        c.close();
        boolean threw = false;
        try {
            c.configureBlocking(false);
        } catch (IOException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void mode() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        c.configureBlocking(false);
        boolean b = c.isBlocking();
        //@ check !b;
        c.configureBlocking(true);
        b = c.isBlocking();
        //@ check b;
        c.close();
    }

    public static void getters() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        Object p = c.provider();
        Object q = c.provider();
        //@ check p != null && p == q;
        Object k = c.blockingLock();
        Object l = c.blockingLock();
        //@ check k != null && k == l;
        c.close();
    }

    public static void wrong_mode() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        c.configureBlocking(false);
        boolean b = c.isBlocking();
        //@ check b;
        c.close();
    }

    public static void wrong_isRegistered() throws IOException {
        AbstractSelectableChannel c = SocketChannel.open();
        boolean b = c.isRegistered();
        //@ check b;
        c.close();
    }

    public static void key(AbstractSelectableChannel c, Selector s) throws Exception {
        /*@ nullable */ SelectionKey k = c.keyFor(s);
        //@ check c != null;
    }

    public static void wrong_key(AbstractSelectableChannel c, Selector s) throws Exception {
        /*@ nullable */ SelectionKey k = c.keyFor(s);
        //@ check c == null;
    }

    public static void register(AbstractSelectableChannel c, Selector s) throws Exception {
        SelectionKey k = c.register(s, SelectionKey.OP_CONNECT, null);
        //@ check k != null;
        /*@ nullable */ SelectionKey j = c.keyFor(s);
        //+RAC@ check j == k;
    }
}
