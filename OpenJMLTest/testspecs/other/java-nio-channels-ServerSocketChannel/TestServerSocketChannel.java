import java.nio.channels.*;

public class TestServerSocketChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        accept(ServerSocketChannel.open());
        System.out.println("DONE");
    }

    public static void open() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        //@ check o & b;
        int v = c.validOps();
        //@ check v == SelectionKey.OP_ACCEPT;
        c.close();
        o = c.isOpen();
        //@ check !o;
    }

    public static void accept(ServerSocketChannel c) throws java.io.IOException {
        c.bind(null);
        c.configureBlocking(false);
        /*@ nullable */ SocketChannel s = c.accept();
        if (s != null) {
            boolean b = s.isBlocking();
            //@ check b;
        }
    }

    public static void wrong_open_1() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        //@ check !(o & b);
    }

    public static void wrong_open_2() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        int v = c.validOps();
        //@ check v != SelectionKey.OP_ACCEPT;
    }

    public static void wrong_open_3() throws java.io.IOException {
        ServerSocketChannel c = ServerSocketChannel.open();
        boolean o = c.isOpen(), b = c.isBlocking();
        int v = c.validOps();
        c.close();
        o = c.isOpen();
        //@ check o;
    }
}
