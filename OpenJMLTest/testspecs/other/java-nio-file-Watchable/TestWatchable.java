import java.nio.file.*;

public class TestWatchable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        register(Path.of("."), FileSystems.getDefault().newWatchService());
        wrong_register(Path.of("."), FileSystems.getDefault().newWatchService());
        System.out.println("DONE");
    }

    public static void register(Watchable p, WatchService w) throws java.io.IOException {
        WatchKey k = p.register(w, StandardWatchEventKinds.ENTRY_CREATE);
        //@ check k != null;
    }

    public static void wrong_register(Watchable p, WatchService w) throws java.io.IOException {
        WatchKey k = p.register(w, StandardWatchEventKinds.ENTRY_CREATE);
        //@ check k == null;
    }
}
