import java.io.*;

public class TestFileFilter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        accept(x -> true, new File("a"));
        wrong_accept(x -> false, new File("a"));
        System.out.println("DONE");
    }

    public static void accept(FileFilter f, File g) {
        boolean b = f.accept(g);
        //@ check b | !b;
    }

    public static void wrong_accept(FileFilter f, File g) {
        boolean b = f.accept(g);
        //@ check b;
    }
}
