import java.nio.channels.*;
import java.util.concurrent.*;

public class TestAsynchronousChannelGroup {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        badSize();
        wrong_badSize();
        shutdown(make());
        wrong_shutdown_1(make());
        wrong_shutdown_2(make());
        shutdownNow(make());
        wrong_shutdownNow_1(make());
        wrong_shutdownNow_2(make());
        pools(threads(), threads());
        wrong_pools_1(threads(), threads());
        wrong_pools_2(threads(), threads());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyAsynchronousChannelGroup extends AsynchronousChannelGroup {
        public MyAsynchronousChannelGroup(java.nio.channels.spi.AsynchronousChannelProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ExecutorService threads() {
        return Executors.newCachedThreadPool(r -> { Thread t = new Thread(r); t.setDaemon(true); return t; });
    }

    // Daemon threads, so that the program ends
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousChannelGroup make() throws java.io.IOException {
        return AsynchronousChannelGroup.withFixedThreadPool(1, r -> { Thread t = new Thread(r); t.setDaemon(true); return t; });
    }

    public static void badSize() throws java.io.IOException {
        boolean thrown = false;
        try { AsynchronousChannelGroup.withFixedThreadPool(0, java.util.concurrent.Executors.defaultThreadFactory()); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void shutdown(AsynchronousChannelGroup g) throws java.io.IOException {
        //@ assume !g.isShutdown();
        boolean b = g.isShutdown();
        //@ check !b;
        g.shutdown();
        b = g.isShutdown();
        //@ check b;
    }

    public static void wrong_badSize() throws java.io.IOException {
        boolean thrown = false;
        try { AsynchronousChannelGroup.withFixedThreadPool(0, java.util.concurrent.Executors.defaultThreadFactory()); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_shutdown_1(AsynchronousChannelGroup g) throws java.io.IOException {
        //@ assume !g.isShutdown();
        boolean b = g.isShutdown();
        //@ check b;
    }

    public static void wrong_shutdown_2(AsynchronousChannelGroup g) throws java.io.IOException {
        //@ assume !g.isShutdown();
        boolean b = g.isShutdown();
        g.shutdown();
        b = g.isShutdown();
        //@ check !b;
    }

    public static void shutdownNow(AsynchronousChannelGroup g) throws Exception {
        g.shutdownNow();
        boolean b = g.isShutdown();
        //@ check b;
        boolean t = g.isTerminated();
        t = g.awaitTermination(1, TimeUnit.SECONDS);
        java.nio.channels.spi.AsynchronousChannelProvider p = g.provider();
        //@ check p == g.provider();
    }

    public static void pools(ExecutorService e, ExecutorService f) throws Exception {
        AsynchronousChannelGroup g = AsynchronousChannelGroup.withCachedThreadPool(e, 1);
        boolean b = g.isShutdown();
        //@ check !b;
        g.shutdown();
        AsynchronousChannelGroup h = AsynchronousChannelGroup.withThreadPool(f);
        b = h.isShutdown();
        //@ check !b;
        h.shutdown();
    }

    public static void wrong_shutdownNow_1(AsynchronousChannelGroup g) throws Exception {
        g.shutdownNow();
        boolean b = g.isShutdown();
        //@ check !b;
    }

    public static void wrong_shutdownNow_2(AsynchronousChannelGroup g) throws Exception {
        g.shutdownNow();
        boolean b = g.isShutdown();
        boolean t = g.isTerminated();
        t = g.awaitTermination(1, TimeUnit.SECONDS);
        java.nio.channels.spi.AsynchronousChannelProvider p = g.provider();
        //@ check p != g.provider();
    }

    public static void wrong_pools_1(ExecutorService e, ExecutorService f) throws Exception {
        AsynchronousChannelGroup g = AsynchronousChannelGroup.withCachedThreadPool(e, 1);
        boolean b = g.isShutdown();
        //@ check b;
    }

    public static void wrong_pools_2(ExecutorService e, ExecutorService f) throws Exception {
        AsynchronousChannelGroup g = AsynchronousChannelGroup.withCachedThreadPool(e, 1);
        boolean b = g.isShutdown();
        g.shutdown();
        AsynchronousChannelGroup h = AsynchronousChannelGroup.withThreadPool(f);
        b = h.isShutdown();
        //@ check b;
    }
}
