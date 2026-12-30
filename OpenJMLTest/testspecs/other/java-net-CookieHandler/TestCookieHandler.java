import java.net.*;

public class TestCookieHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        setDefault(new CookieManager());
        wrong_setDefault_1(new CookieManager());
        wrong_setDefault_2(new CookieManager());
        use(new CookieManager(), URI.create("http://a.b"));
        wrong_use(new CookieManager(), URI.create("http://a.b"));
        System.out.println("DONE");
    }

    public static void setDefault(CookieHandler h) throws java.io.IOException {
        CookieHandler.setDefault(h);
        //@ check CookieHandler.getDefault() == h;
        CookieHandler.setDefault(null);
        //@ check CookieHandler.getDefault() == null;
    }

    public static void use(CookieHandler h, URI u) throws java.io.IOException {
        java.util.Map<String, java.util.List<String>> m = new java.util.HashMap<>();
        java.util.Map<String, java.util.List<String>> r = h.get(u, m);
        //@ check r != null;
        h.put(u, m);
    }

    public static void wrong_setDefault_1(CookieHandler h) throws java.io.IOException {
        CookieHandler.setDefault(h);
        //@ check CookieHandler.getDefault() != h;
    }

    public static void wrong_setDefault_2(CookieHandler h) throws java.io.IOException {
        CookieHandler.setDefault(h);
        CookieHandler.setDefault(null);
        //@ check CookieHandler.getDefault() != null;
    }

    public static void wrong_use(CookieHandler h, URI u) throws java.io.IOException {
        java.util.Map<String, java.util.List<String>> m = new java.util.HashMap<>();
        java.util.Map<String, java.util.List<String>> r = h.get(u, m);
        //@ check r == null;
        h.put(u, m);
    }
}
