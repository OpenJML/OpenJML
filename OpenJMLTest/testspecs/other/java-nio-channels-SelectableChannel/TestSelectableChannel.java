import java.nio.channels.*;

public class TestSelectableChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        blocking(SocketChannel.open());
        wrong_blocking_1(SocketChannel.open());
        wrong_blocking_2(SocketChannel.open());
        System.out.println("DONE");
    }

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
}
