import java.nio.file.*;
import java.util.concurrent.TimeUnit;

public class TestWatchService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException, InterruptedException {
        use(FileSystems.getDefault().newWatchService());
        wrong_use(FileSystems.getDefault().newWatchService());
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException, InterruptedException {
        take(null);
        wrong_take(null);
    }

    public static void use(WatchService w) throws java.io.IOException, InterruptedException {
        /*@ nullable */ WatchKey k = w.poll();
        k = w.poll(1, TimeUnit.MILLISECONDS);
        boolean closed = false;
        w.close();
        try { w.poll(); } catch (ClosedWatchServiceException e) { closed = true; }
        //@ check w != null;
    }

    public static void wrong_use(WatchService w) throws java.io.IOException, InterruptedException {
        /*@ nullable */ WatchKey k = w.poll();
        k = w.poll(1, TimeUnit.MILLISECONDS);
        boolean closed = false;
        w.close();
        try { w.poll(); } catch (ClosedWatchServiceException e) { closed = true; }
        //@ check w == null;
    }

    public static void take(WatchService w) throws java.io.IOException, InterruptedException {
        WatchKey k = w.take();
        //@ check k != null;
    }

    public static void wrong_take(WatchService w) throws java.io.IOException, InterruptedException {
        WatchKey k = w.take();
        //@ check k == null;
    }
}
