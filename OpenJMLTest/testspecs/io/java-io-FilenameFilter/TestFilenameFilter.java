import java.io.*;

public class TestFilenameFilter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        accept(new Suffix());
        wrong_accept(new Suffix());
        System.out.println("DONE");
    }

    static class Suffix implements FilenameFilter {
        public Suffix() { }
        //@ also public normal_behavior
        //@   ensures \result == (name.length() > 3);
        //@ pure
        public boolean accept(File dir, String name) { return name.length() > 3; }
    }

    public static void accept(Suffix f) {
        boolean b = f.accept(new File("a"), "abcd"), c = f.accept(new File("a"), "abc");
        //@ check b & !c;
    }

    public static void wrong_accept(FilenameFilter f) {
        boolean b = f.accept(new File("a"), "abc");
        //@ check b;
    }
}
