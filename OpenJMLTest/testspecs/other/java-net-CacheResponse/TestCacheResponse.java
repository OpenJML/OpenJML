import java.net.*;
import java.util.*;

public class TestCacheResponse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        System.out.println("DONE");
    }

    static class Empty extends CacheResponse {
        //@ also public normal_behavior
        //@ pure
        public Map<String, List<String>> getHeaders() { return new HashMap<>(); }
        //@ also public normal_behavior
        //@   assignable \nothing;
        public java.io.InputStream getBody() { return java.io.InputStream.nullInputStream(); }
    }

    public static void empty() throws java.io.IOException {
        CacheResponse r = new Empty();
        Map<String, List<String>> m = r.getHeaders();
        //@ check m != null;
        java.io.InputStream i = r.getBody();
        //@ check i != null;
    }

    public static void wrong_empty_1() throws java.io.IOException {
        CacheResponse r = new Empty();
        Map<String, List<String>> m = r.getHeaders();
        //@ check m == null;
    }

    public static void wrong_empty_2() throws java.io.IOException {
        CacheResponse r = new Empty();
        Map<String, List<String>> m = r.getHeaders();
        java.io.InputStream i = r.getBody();
        //@ check i == null;
    }
}
