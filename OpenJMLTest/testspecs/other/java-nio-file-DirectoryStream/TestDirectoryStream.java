import java.nio.file.*;
import java.io.IOException;

public class TestDirectoryStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        iterate(Files.newDirectoryStream(Path.of(".")));
        wrong_iterate(Files.newDirectoryStream(Path.of(".")));
        filter((Path x) -> true, Path.of("a"));
        wrong_filter((Path x) -> true, Path.of("a"));
        System.out.println("DONE");
    }

    public static void iterate(DirectoryStream<Path> s) throws java.io.IOException {
        java.util.Iterator<Path> i = s.iterator();
        //@ check i != null;
        s.close();
    }

    public static void filter(DirectoryStream.Filter<Path> f, Path p) throws java.io.IOException {
        boolean b = f.accept(p);
        //@ check b || !b;
    }

    public static void wrong_iterate(DirectoryStream<Path> s) throws java.io.IOException {
        java.util.Iterator<Path> i = s.iterator();
        //@ check i == null;
        s.close();
    }

    public static void wrong_filter(DirectoryStream.Filter<Path> f, Path p) throws java.io.IOException {
        boolean b = f.accept(p);
        //@ check !(b || !b);
    }
}
