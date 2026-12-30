import java.net.*;

public class TestCookiePolicy {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        all(new HttpCookie("n", "v"));
        wrong_all(new HttpCookie("n", "v"));
        none(new HttpCookie("n", "v"));
        wrong_none(new HttpCookie("n", "v"));
        original(new HttpCookie("n", "v"));
        wrong_original(new HttpCookie("n", "v"));
        different();
        wrong_different();
        System.out.println("DONE");
    }

    public static void all(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_ALL.shouldAccept(null, c);
        //@ check b;
    }

    public static void none(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_NONE.shouldAccept(null, c);
        //@ check !b;
    }

    public static void original(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_ORIGINAL_SERVER.shouldAccept(null, c);
        //@ check !b;
    }

    public static void different() {
        //@ check CookiePolicy.ACCEPT_ALL != CookiePolicy.ACCEPT_NONE;
    }

    public static void wrong_all(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_ALL.shouldAccept(null, c);
        //@ check !b;
    }

    public static void wrong_none(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_NONE.shouldAccept(null, c);
        //@ check b;
    }

    public static void wrong_original(HttpCookie c) {
        boolean b = CookiePolicy.ACCEPT_ORIGINAL_SERVER.shouldAccept(null, c);
        //@ check b;
    }

    public static void wrong_different() {
        //@ check CookiePolicy.ACCEPT_ALL == CookiePolicy.ACCEPT_NONE;
    }
}
