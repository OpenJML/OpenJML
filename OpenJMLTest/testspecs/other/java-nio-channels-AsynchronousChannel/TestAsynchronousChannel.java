import java.nio.channels.*;

public class TestAsynchronousChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(AsynchronousSocketChannel.open());
        wrong_close(AsynchronousSocketChannel.open());
        System.out.println("DONE");
    }

    public static void close(AsynchronousChannel c) throws java.io.IOException {
        c.close();
        //@ check !c.isOpen();
    }

    public static void wrong_close(AsynchronousChannel c) throws java.io.IOException {
        c.close();
        //@ check c.isOpen();
    }
}
