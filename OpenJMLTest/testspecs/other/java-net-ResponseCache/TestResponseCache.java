import java.net.*;
import java.util.*;

public class TestResponseCache {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        setDefault();
        wrong_setDefault_1();
        wrong_setDefault_2();
        System.out.println("DONE");
    }

    static class None extends ResponseCache {
        //@ also public normal_behavior
        //@   assignable \nothing;
        //@   ensures \result == null;
        public /*@ nullable */ CacheResponse get(URI uri, String rqstMethod, Map<String, List<String>> rqstHeaders) { return null; }
        //@ also public normal_behavior
        //@   assignable \nothing;
        //@   ensures \result == null;
        public /*@ nullable */ CacheRequest put(URI uri, URLConnection conn) { return null; }
    }

    public static void setDefault() throws java.io.IOException {
        ResponseCache c = new None();
        ResponseCache.setDefault(c);
        /*@ nullable */ ResponseCache d = ResponseCache.getDefault();
        //@ check d == c;
        ResponseCache.setDefault(null);
        d = ResponseCache.getDefault();
        //@ check d == null;
    }

    public static void wrong_setDefault_1() throws java.io.IOException {
        ResponseCache c = new None();
        ResponseCache.setDefault(c);
        /*@ nullable */ ResponseCache d = ResponseCache.getDefault();
        //@ check d != c;
    }

    public static void wrong_setDefault_2() throws java.io.IOException {
        ResponseCache c = new None();
        ResponseCache.setDefault(c);
        /*@ nullable */ ResponseCache d = ResponseCache.getDefault();
        ResponseCache.setDefault(null);
        d = ResponseCache.getDefault();
        //@ check d != null;
    }
}
