import java.net.*;

public class TestFileNameMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        type(URLConnection.getFileNameMap());
        wrong_type(URLConnection.getFileNameMap());
        System.out.println("DONE");
    }

    public static void type(FileNameMap m) {
        /*@ nullable */ String s = m.getContentTypeFor("a.txt");
        //@ check m != null;
    }

    public static void wrong_type(FileNameMap m) {
        /*@ nullable */ String s = m.getContentTypeFor("a.txt");
        //@ check m == null;
    }
}
