import java.net.*;

public class TestContentHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        get(new Text(), new URL("http://localhost/").openConnection());
        wrong_get(new Text(), new URL("http://localhost/").openConnection());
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
}
