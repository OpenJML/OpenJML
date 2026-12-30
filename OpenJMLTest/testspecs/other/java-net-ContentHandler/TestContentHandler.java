import java.net.*;

public class TestContentHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        get(new Text(), new URL("http://localhost/").openConnection());
        wrong_get(new Text(), new URL("http://localhost/").openConnection());
        getAs(new Text(), new URL("http://localhost/").openConnection(), new Class<?>[]{ String.class });
        wrong_getAs(new Text(), new URL("http://localhost/").openConnection(), new Class<?>[]{ String.class });
        System.out.println("DONE");
    }

    static class Text extends ContentHandler {
        //@ also public normal_behavior
        //@   assignable \nothing;
        //@   ensures \result instanceof String;
        public Object getContent(URLConnection urlc) { return "text"; }
    }

    public static void get(Text t, URLConnection c) throws java.io.IOException {
        /*@ nullable */ Object o = t.getContent(c);
        //@ check o instanceof String;
    }

    public static void wrong_get(Text t, URLConnection c) throws java.io.IOException {
        /*@ nullable */ Object o = t.getContent(c);
        //@ check !(o instanceof String);
    }

    public static void getAs(ContentHandler h, URLConnection c, Class<?>[] k) throws java.io.IOException {
        /*@ nullable */ Object o = h.getContent(c);
        o = h.getContent(c, k);
        //@ check k.length == \old(k.length);
    }

    public static void wrong_getAs(ContentHandler h, URLConnection c, Class<?>[] k) throws java.io.IOException {
        /*@ nullable */ Object o = h.getContent(c);
        o = h.getContent(c, k);
        //@ check !(k.length == \old(k.length));
    }
}
