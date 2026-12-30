import java.net.*;

public class TestURLStreamHandlerFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        none();
        wrong_none();
        System.out.println("DONE");
    }

    static class None implements URLStreamHandlerFactory {
        //@ also public normal_behavior
        //@   assignable \nothing;
        //@   ensures \result == null;
        public /*@ nullable */ URLStreamHandler createURLStreamHandler(String protocol) { return null; }
    }

    public static void none() {
        /*@ nullable */ URLStreamHandler h = new None().createURLStreamHandler("http");
        //@ check h == null;
    }

    public static void wrong_none() {
        /*@ nullable */ URLStreamHandler h = new None().createURLStreamHandler("http");
        //@ check h != null;
    }
}
