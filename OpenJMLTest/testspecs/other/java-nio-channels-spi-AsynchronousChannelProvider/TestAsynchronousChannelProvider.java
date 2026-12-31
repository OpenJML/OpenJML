import java.nio.channels.spi.*;
import java.nio.channels.*;
import java.util.concurrent.*;

public class TestAsynchronousChannelProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open(AsynchronousChannelProvider.provider());
        wrong_open_1(AsynchronousChannelProvider.provider());
        wrong_open_2(AsynchronousChannelProvider.provider());
        openServer(AsynchronousChannelProvider.provider());
        wrong_openServer(AsynchronousChannelProvider.provider());
        openGroups(AsynchronousChannelProvider.provider(), threads(), Executors.newCachedThreadPool(threads()));
        wrong_openGroups_1(AsynchronousChannelProvider.provider(), threads(), Executors.newCachedThreadPool(threads()));
        wrong_openGroups_2(AsynchronousChannelProvider.provider(), threads(), Executors.newCachedThreadPool(threads()));
        badSize(AsynchronousChannelProvider.provider(), threads());
        wrong_badSize(AsynchronousChannelProvider.provider(), threads());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyAsynchronousChannelProvider extends AsynchronousChannelProvider {
        public MyAsynchronousChannelProvider() {
            super();
            //@ check this != null;
        }
    }

    // Makes daemon threads, so that the program ends
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ThreadFactory threads() { return r -> { Thread t = new Thread(r); t.setDaemon(true); return t; }; }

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

    public static void openServer(AsynchronousChannelProvider p) throws java.io.IOException {
        AsynchronousServerSocketChannel c = p.openAsynchronousServerSocketChannel(null);
        boolean b = c.isOpen();
        //@ check b;
        c.close();
    }

    public static void openGroups(AsynchronousChannelProvider p, ThreadFactory f, ExecutorService e) throws java.io.IOException {
        AsynchronousChannelGroup g = p.openAsynchronousChannelGroup(1, f), h = p.openAsynchronousChannelGroup(e, 0);
        boolean b = g.isShutdown(), c = h.isShutdown();
        //@ check !b;
        //@ check !c;
        g.shutdown();
        h.shutdown();
    }

    public static void badSize(AsynchronousChannelProvider p, ThreadFactory f) throws java.io.IOException {
        boolean thrown = false;
        try { p.openAsynchronousChannelGroup(0, f); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_openServer(AsynchronousChannelProvider p) throws java.io.IOException {
        AsynchronousServerSocketChannel c = p.openAsynchronousServerSocketChannel(null);
        boolean b = c.isOpen();
        //@ check !b;
        c.close();
    }

    public static void wrong_openGroups_1(AsynchronousChannelProvider p, ThreadFactory f, ExecutorService e) throws java.io.IOException {
        AsynchronousChannelGroup g = p.openAsynchronousChannelGroup(1, f), h = p.openAsynchronousChannelGroup(e, 0);
        boolean b = g.isShutdown(), c = h.isShutdown();
        //@ check b;
    }

    public static void wrong_openGroups_2(AsynchronousChannelProvider p, ThreadFactory f, ExecutorService e) throws java.io.IOException {
        AsynchronousChannelGroup g = p.openAsynchronousChannelGroup(1, f), h = p.openAsynchronousChannelGroup(e, 0);
        boolean b = g.isShutdown(), c = h.isShutdown();
        //@ check c;
    }

    public static void wrong_badSize(AsynchronousChannelProvider p, ThreadFactory f) throws java.io.IOException {
        boolean thrown = false;
        try { p.openAsynchronousChannelGroup(0, f); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
