import java.nio.channels.*;

public class TestAsynchronousServerSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        System.out.println("DONE");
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
}
