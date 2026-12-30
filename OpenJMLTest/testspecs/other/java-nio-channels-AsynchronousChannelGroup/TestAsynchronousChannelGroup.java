import java.nio.channels.*;

public class TestAsynchronousChannelGroup {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        badSize();
        wrong_badSize();
        shutdown(make());
        wrong_shutdown_1(make());
        wrong_shutdown_2(make());
        System.out.println("DONE");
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
}
