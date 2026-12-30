import java.net.*;

public class TestContentHandlerFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create((String m) -> null);
        wrong_create((String m) -> null);
        System.out.println("DONE");
    }

    public static void create(ContentHandlerFactory f) {
        /*@ nullable */ ContentHandler h = f.createContentHandler("text/plain");
        //@ check f != null;
    }

    public static void wrong_create(ContentHandlerFactory f) {
        /*@ nullable */ ContentHandler h = f.createContentHandler("text/plain");
        //@ check f == null;
    }
}
