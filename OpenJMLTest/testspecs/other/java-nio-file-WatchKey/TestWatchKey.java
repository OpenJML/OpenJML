import java.nio.file.*;

public class TestWatchKey {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        use(Path.of(".").register(FileSystems.getDefault().newWatchService(), StandardWatchEventKinds.ENTRY_CREATE));
        wrong_use_1(Path.of(".").register(FileSystems.getDefault().newWatchService(), StandardWatchEventKinds.ENTRY_CREATE));
        wrong_use_2(Path.of(".").register(FileSystems.getDefault().newWatchService(), StandardWatchEventKinds.ENTRY_CREATE));
        wrong_use_3(Path.of(".").register(FileSystems.getDefault().newWatchService(), StandardWatchEventKinds.ENTRY_CREATE));
        wrong_use_4(Path.of(".").register(FileSystems.getDefault().newWatchService(), StandardWatchEventKinds.ENTRY_CREATE));
        System.out.println("DONE");
    }

    public static void use(WatchKey k) throws java.io.IOException {
        Watchable w = k.watchable();
        //@ check w == k.watchable();
        java.util.List<WatchEvent<?>> l = k.pollEvents();
        //@ check l != null;
        boolean b = k.reset();
        //@ check b == k.isValid();
        k.cancel();
        //@ check !k.isValid();
    }

    public static void wrong_use_1(WatchKey k) throws java.io.IOException {
        Watchable w = k.watchable();
        //@ check w != k.watchable();
    }

    public static void wrong_use_2(WatchKey k) throws java.io.IOException {
        Watchable w = k.watchable();
        java.util.List<WatchEvent<?>> l = k.pollEvents();
        //@ check l == null;
    }

    public static void wrong_use_3(WatchKey k) throws java.io.IOException {
        Watchable w = k.watchable();
        java.util.List<WatchEvent<?>> l = k.pollEvents();
        boolean b = k.reset();
        //@ check b != k.isValid();
    }

    public static void wrong_use_4(WatchKey k) throws java.io.IOException {
        Watchable w = k.watchable();
        java.util.List<WatchEvent<?>> l = k.pollEvents();
        boolean b = k.reset();
        k.cancel();
        //@ check k.isValid();
    }
}
