import java.nio.channels.spi.*;
import java.nio.channels.*;

public class TestSelectorProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open(SelectorProvider.provider());
        wrong_open_1(SelectorProvider.provider());
        wrong_open_2(SelectorProvider.provider());
        wrong_open_3(SelectorProvider.provider());
        wrong_open_4(SelectorProvider.provider());
        openDatagram(SelectorProvider.provider());
        wrong_openDatagram_1(SelectorProvider.provider());
        wrong_openDatagram_2(SelectorProvider.provider());
        openServer(SelectorProvider.provider());
        wrong_openServer_1(SelectorProvider.provider());
        wrong_openServer_2(SelectorProvider.provider());
        openOthers(SelectorProvider.provider());
        wrong_openOthers_1(SelectorProvider.provider());
        wrong_openOthers_2(SelectorProvider.provider());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MySelectorProvider extends SelectorProvider {
        public MySelectorProvider() {
            super();
            //@ check this != null;
        }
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

    public static void openDatagram(SelectorProvider p) throws java.io.IOException {
        DatagramChannel c = p.openDatagramChannel(), d = p.openDatagramChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check a;
        //@ check b;
        c.close();
        d.close();
    }

    public static void openServer(SelectorProvider p) throws java.io.IOException {
        ServerSocketChannel c = p.openServerSocketChannel(), d = p.openServerSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check a;
        //@ check b;
        c.close();
        d.close();
    }

    public static void openOthers(SelectorProvider p) throws java.io.IOException {
        SocketChannel c = p.openSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen();
        //@ check a;
        c.close();
        Pipe q = p.openPipe();
        //@ check q != null;
        /*@ nullable */ Channel i = p.inheritedChannel();
    }

    public static void wrong_openDatagram_1(SelectorProvider p) throws java.io.IOException {
        DatagramChannel c = p.openDatagramChannel(), d = p.openDatagramChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check !a;
    }

    public static void wrong_openDatagram_2(SelectorProvider p) throws java.io.IOException {
        DatagramChannel c = p.openDatagramChannel(), d = p.openDatagramChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check !b;
    }

    public static void wrong_openServer_1(SelectorProvider p) throws java.io.IOException {
        ServerSocketChannel c = p.openServerSocketChannel(), d = p.openServerSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check !a;
    }

    public static void wrong_openServer_2(SelectorProvider p) throws java.io.IOException {
        ServerSocketChannel c = p.openServerSocketChannel(), d = p.openServerSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen(), b = d.isOpen();
        //@ check !b;
    }

    public static void wrong_openOthers_1(SelectorProvider p) throws java.io.IOException {
        SocketChannel c = p.openSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen();
        //@ check !a;
    }

    public static void wrong_openOthers_2(SelectorProvider p) throws java.io.IOException {
        SocketChannel c = p.openSocketChannel(java.net.StandardProtocolFamily.INET);
        boolean a = c.isOpen();
        c.close();
        Pipe q = p.openPipe();
        //@ check q == null;
    }
}
