import java.nio.channels.spi.*;

public class TestAsynchronousChannelProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open(AsynchronousChannelProvider.provider());
        wrong_open_1(AsynchronousChannelProvider.provider());
        wrong_open_2(AsynchronousChannelProvider.provider());
        System.out.println("DONE");
    }

    public static void open(AsynchronousChannelProvider p) throws java.io.IOException {
        java.nio.channels.AsynchronousSocketChannel c = p.openAsynchronousSocketChannel(null);
        //@ check c.isOpen();
        c.close();
        //@ check !c.isOpen();
    }

    public static void wrong_open_1(AsynchronousChannelProvider p) throws java.io.IOException {
        java.nio.channels.AsynchronousSocketChannel c = p.openAsynchronousSocketChannel(null);
        //@ check !c.isOpen();
    }

    public static void wrong_open_2(AsynchronousChannelProvider p) throws java.io.IOException {
        java.nio.channels.AsynchronousSocketChannel c = p.openAsynchronousSocketChannel(null);
        c.close();
        //@ check c.isOpen();
    }
}
