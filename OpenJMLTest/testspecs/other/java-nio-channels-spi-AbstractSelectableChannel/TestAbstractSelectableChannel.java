import java.io.IOException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SocketChannel;
import java.nio.channels.spi.AbstractSelectableChannel;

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
        System.out.println("DONE");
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
}
