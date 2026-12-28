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
}
