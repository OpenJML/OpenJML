import java.nio.file.*;

public class TestWatchEvent {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(new Event());
        wrong_query_1(new Event());
        wrong_query_2(new Event());
        wrong_query_3(new Event());
        wrong_query_4(new Event());
        modifier(new MyModifier());
        wrong_modifier(new MyModifier());
        System.out.println("DONE");
    }

    static class MyModifier implements WatchEvent.Modifier {
        public MyModifier() { }
        public String name() { return "a"; }
    }

    static class Event implements WatchEvent<Path> {
        public Event() { }
        public WatchEvent.Kind<Path> kind() { return StandardWatchEventKinds.ENTRY_CREATE; }
        public int count() { return 1; }
        public /*@ nullable */ Path context() { return null; }
    }

    public static void query(WatchEvent<Path> e) {
        int n = e.count();
        //@ check n >= 1;
        WatchEvent.Kind<Path> k = e.kind();
        //@ check k == e.kind();
        String s = k.name();
        //@ check s == k.name();
        /*@ nullable */ Path p = e.context();
        //@ check p == e.context();
        // k.type() is not tested, because of issue #1465
    }

    public static void wrong_query_1(WatchEvent<Path> e) {
        int n = e.count();
        //@ check !(n >= 1);
    }

    public static void wrong_query_2(WatchEvent<Path> e) {
        int n = e.count();
        WatchEvent.Kind<Path> k = e.kind();
        //@ check k != e.kind();
    }

    public static void wrong_query_3(WatchEvent<Path> e) {
        int n = e.count();
        WatchEvent.Kind<Path> k = e.kind();
        String s = k.name();
        //@ check s != k.name();
    }

    public static void wrong_query_4(WatchEvent<Path> e) {
        int n = e.count();
        WatchEvent.Kind<Path> k = e.kind();
        String s = k.name();
        /*@ nullable */ Path p = e.context();
        //@ check p != e.context();
    }

    public static void modifier(WatchEvent.Modifier m) {
        String s = m.name();
        //@ check s == m.name();
    }

    public static void wrong_modifier(WatchEvent.Modifier m) {
        String s = m.name();
        //@ check s != m.name();
    }
}
