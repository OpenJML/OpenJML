import java.nio.file.*;

public class TestWatchable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        register(Path.of("."), FileSystems.getDefault().newWatchService());
        wrong_register(Path.of("."), FileSystems.getDefault().newWatchService());
        registerKinds(Path.of("."), FileSystems.getDefault().newWatchService(), new WatchEvent.Kind<?>[]{ StandardWatchEventKinds.ENTRY_CREATE });
        wrong_registerKinds(Path.of("."), FileSystems.getDefault().newWatchService(), new WatchEvent.Kind<?>[]{ StandardWatchEventKinds.ENTRY_CREATE });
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

    public static void registerKinds(Watchable p, WatchService w, WatchEvent.Kind<?>[] k) throws java.io.IOException {
        WatchKey r = p.register(w, k, new WatchEvent.Modifier[0]);
        //@ check r != null;
    }

    public static void wrong_registerKinds(Watchable p, WatchService w, WatchEvent.Kind<?>[] k) throws java.io.IOException {
        WatchKey r = p.register(w, k, new WatchEvent.Modifier[0]);
        //@ check r == null;
    }
}
