import java.net.*;

public class TestCookieStore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        wrong_use_1(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        wrong_use_2(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        wrong_use_3(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        wrong_use_4(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        wrong_use_5(new CookieManager().getCookieStore(), URI.create("http://a.b"));
        System.out.println("DONE");
    }

    public static void use(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        //@ check c.getName() == "n";
        java.util.List<HttpCookie> l = s.get(u);
        //@ check l != null;
        l = s.getCookies();
        //@ check l != null;
        java.util.List<URI> m = s.getURIs();
        //@ check m != null;
        boolean b = s.remove(u, c);
        b = s.removeAll();
        //@ check c.getName() == "n";
    }

    public static void wrong_use_1(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        //@ check c.getName() != "n";
    }

    public static void wrong_use_2(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        java.util.List<HttpCookie> l = s.get(u);
        //@ check l == null;
    }

    public static void wrong_use_3(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        java.util.List<HttpCookie> l = s.get(u);
        l = s.getCookies();
        //@ check l == null;
    }

    public static void wrong_use_4(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        java.util.List<HttpCookie> l = s.get(u);
        l = s.getCookies();
        java.util.List<URI> m = s.getURIs();
        //@ check m == null;
    }

    public static void wrong_use_5(CookieStore s, URI u) {
        HttpCookie c = new HttpCookie("n", "v");
        s.add(u, c);
        java.util.List<HttpCookie> l = s.get(u);
        l = s.getCookies();
        java.util.List<URI> m = s.getURIs();
        boolean b = s.remove(u, c);
        b = s.removeAll();
        //@ check c.getName() != "n";
    }
}
