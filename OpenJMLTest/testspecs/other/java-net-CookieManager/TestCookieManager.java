import java.net.*;
import java.util.*;

public class TestCookieManager {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        store(new CookieManager().getCookieStore());
        wrong_store_1(new CookieManager().getCookieStore());
        wrong_store_2(new CookieManager().getCookieStore());
        get(new CookieManager(), URI.create("http://localhost/"));
        wrong_get(new CookieManager(), URI.create("http://localhost/"));
        System.out.println("DONE");
    }

    public static void store(CookieStore s) throws java.io.IOException {
        CookieManager m = new CookieManager(s, null);
        CookieStore t = m.getCookieStore();
        //@ check t == s;
        m.setCookiePolicy(CookiePolicy.ACCEPT_ALL);
        t = m.getCookieStore();
        //@ check t == s;
    }

    public static void get(CookieManager m, URI u) throws java.io.IOException {
        Map<String, List<String>> h = m.get(u, new HashMap<>());
        //@ check h != null;
    }

    public static void wrong_store_1(CookieStore s) throws java.io.IOException {
        CookieManager m = new CookieManager(s, null);
        CookieStore t = m.getCookieStore();
        //@ check t != s;
    }

    public static void wrong_store_2(CookieStore s) throws java.io.IOException {
        CookieManager m = new CookieManager(s, null);
        CookieStore t = m.getCookieStore();
        m.setCookiePolicy(CookiePolicy.ACCEPT_ALL);
        t = m.getCookieStore();
        //@ check t != s;
    }

    public static void wrong_get(CookieManager m, URI u) throws java.io.IOException {
        Map<String, List<String>> h = m.get(u, new HashMap<>());
        //@ check h == null;
    }
}
