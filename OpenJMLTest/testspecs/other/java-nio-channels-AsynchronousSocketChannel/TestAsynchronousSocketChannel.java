import java.nio.channels.*;

public class TestAsynchronousSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        badRead(AsynchronousSocketChannel.open(), java.nio.ByteBuffer.allocate(4).asReadOnlyBuffer());
        wrong_badRead(AsynchronousSocketChannel.open(), java.nio.ByteBuffer.allocate(4).asReadOnlyBuffer());
        System.out.println("DONE");
    }

    public static void open() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        //@ check c.isOpen();
        AsynchronousSocketChannel d = c.bind(null);
        //@ check d == c;
        c.close();
        //@ check !c.isOpen();
    }

    public static void badRead(AsynchronousSocketChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.isReadOnly();
        boolean thrown = false;
        try { c.read(b); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_open_1() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        //@ check !c.isOpen();
    }

    public static void wrong_open_2() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        AsynchronousSocketChannel d = c.bind(null);
        //@ check d != c;
    }

    public static void wrong_open_3() throws java.io.IOException {
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        AsynchronousSocketChannel d = c.bind(null);
        c.close();
        //@ check c.isOpen();
    }

    public static void wrong_badRead(AsynchronousSocketChannel c, java.nio.ByteBuffer b) throws java.io.IOException {
        //@ assume b.isReadOnly();
        boolean thrown = false;
        try { c.read(b); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
