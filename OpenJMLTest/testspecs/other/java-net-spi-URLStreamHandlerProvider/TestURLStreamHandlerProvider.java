import java.net.spi.*;
import java.net.*;

public class TestURLStreamHandlerProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create(new Provider());
        System.out.println("DONE");
    }

    static class Provider extends URLStreamHandlerProvider {
        public Provider() { }
        public /*@ nullable */ URLStreamHandler createURLStreamHandler(String protocol) { return null; }
    }

    public static void create(URLStreamHandlerProvider p) {
        /*@ nullable */ URLStreamHandler h = p.createURLStreamHandler("a");
        //@ check p != null;
    }
}
