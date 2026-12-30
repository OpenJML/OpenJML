import java.nio.channels.spi.*;

public class TestSelectorProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open(SelectorProvider.provider());
        wrong_open_1(SelectorProvider.provider());
        wrong_open_2(SelectorProvider.provider());
        wrong_open_3(SelectorProvider.provider());
        wrong_open_4(SelectorProvider.provider());
        System.out.println("DONE");
    }

    public static void open(SelectorProvider p) throws java.io.IOException {
        java.nio.channels.SocketChannel c = p.openSocketChannel();
        //@ check c.isOpen();
        java.nio.channels.Selector s = p.openSelector();
        //@ check s.isOpen();
        s.close();
        //@ check !s.isOpen();
        c.close();
        //@ check !c.isOpen();
    }

    public static void wrong_open_1(SelectorProvider p) throws java.io.IOException {
        java.nio.channels.SocketChannel c = p.openSocketChannel();
        //@ check !c.isOpen();
    }

    public static void wrong_open_2(SelectorProvider p) throws java.io.IOException {
        java.nio.channels.SocketChannel c = p.openSocketChannel();
        java.nio.channels.Selector s = p.openSelector();
        //@ check !s.isOpen();
    }

    public static void wrong_open_3(SelectorProvider p) throws java.io.IOException {
        java.nio.channels.SocketChannel c = p.openSocketChannel();
        java.nio.channels.Selector s = p.openSelector();
        s.close();
        //@ check s.isOpen();
    }

    public static void wrong_open_4(SelectorProvider p) throws java.io.IOException {
        java.nio.channels.SocketChannel c = p.openSocketChannel();
        java.nio.channels.Selector s = p.openSelector();
        s.close();
        c.close();
        //@ check c.isOpen();
    }
}
