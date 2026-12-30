import java.nio.charset.spi.*;
import java.nio.charset.*;

public class TestCharsetProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        provider(new MyProvider());
        wrong_provider(new MyProvider());
        System.out.println("DONE");
    }

    static class MyProvider extends CharsetProvider {
        public MyProvider() { }
        public java.util.Iterator<Charset> charsets() { return java.util.List.of(StandardCharsets.UTF_8).iterator(); }
        public /*@ nullable */ Charset charsetForName(String name) { return null; }
    }

    public static void provider(CharsetProvider p) {
        java.util.Iterator<Charset> i = p.charsets();
        //@ check i != null;
        /*@ nullable */ Charset c = p.charsetForName("a");
    }

    public static void wrong_provider(CharsetProvider p) {
        java.util.Iterator<Charset> i = p.charsets();
        //@ check i == null;
        /*@ nullable */ Charset c = p.charsetForName("a");
    }
}
