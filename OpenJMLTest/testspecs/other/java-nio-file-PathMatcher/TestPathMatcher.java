import java.nio.file.*;

public class TestPathMatcher {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        matches(FileSystems.getDefault().getPathMatcher("glob:*"), Path.of("a"));
        wrong_matches(FileSystems.getDefault().getPathMatcher("glob:*"), Path.of("a"));
        System.out.println("DONE");
    }

    public static void matches(PathMatcher m, Path p) {
        boolean b = m.matches(p);
        //@ check b || !b;
    }

    public static void wrong_matches(PathMatcher m, Path p) {
        boolean b = m.matches(p);
        //@ check !(b || !b);
    }
}
