import java.net.http.*;
import java.util.*;

public class TestHttpHeaders {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(make());
        number(make());
        equality(make());
        construct(new HashMap<String,List<String>>());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static HttpHeaders make() { return HttpHeaders.of(Map.of("a", List.of("5", "6")), (x, y) -> true); }

    public static void query(HttpHeaders h) {
        Optional<String> f = h.firstValue("a");
        List<String> l = h.allValues("b");
        Map<String,List<String>> m = h.map();
        String s = h.toString();
        //@ check f != null & l != null & m != null & s != null;
    }

    public static void number(HttpHeaders h) {
        try {
            OptionalLong f = h.firstValueAsLong("a");
            //@ check f != null;
        } catch (NumberFormatException e) { }
    }

    public static void equality(HttpHeaders h) {
        boolean e = h.equals(h), f = h.equals("a"), g = h.equals(null);
        int i = h.hashCode();
        int k = h.hashCode();
        //@ check e & !f & !g & i == k;
    }

    public static void construct(Map<String,List<String>> m) {
        try {
            HttpHeaders h = HttpHeaders.of(m, (x, y) -> true);
            //@ check h != null;
        } catch (RuntimeException e) { }
    }
}
