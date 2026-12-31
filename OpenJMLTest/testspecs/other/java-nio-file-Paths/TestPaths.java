import java.nio.file.*;

public class TestPaths {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get("a");
        wrong_get("a");
        getUri(java.net.URI.create("file:///a"));
        wrong_getUri(java.net.URI.create("file:///a"));
        System.out.println("DONE");
    }

    public static void get(String s) {
        Path p = Paths.get(s, "b");
        //@ check p != null;
    }

    public static void getUri(java.net.URI u) {
        Path p = Paths.get(u);
        //@ check p != null;
    }

    public static void wrong_get(String s) {
        Path p = Paths.get(s, "b");
        //@ check p == null;
    }

    public static void wrong_getUri(java.net.URI u) {
        Path p = Paths.get(u);
        //@ check p == null;
    }
}
