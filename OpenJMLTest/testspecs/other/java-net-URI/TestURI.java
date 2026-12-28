import java.net.*;

public class TestURI {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        fragment_ctor3();
        fragment_ctor4();
        fragment_ctor5();
        fragment_ctor7();
        nullArguments();
        nullArguments_all();
        guarded();
        wrong_ctor3();
        wrong_ctor4();
        wrong_ctor5();
        wrong_ctor7();
        wrong_getScheme();
        wrong_getRawAuthority();
        wrong_getAuthority();
        wrong_getRawUserInfo();
        wrong_getUserInfo();
        wrong_getHost();
        wrong_getRawQuery();
        wrong_getQuery();
        wrong_getRawFragment();
        wrong_getFragment();
        wrong_getRawPath();
        wrong_getPath();
        System.out.println("DONE");
    }

    public static void fragment_ctor3() throws Exception {
        URI u = new URI("mailto", "a@example.org", "f");
        //-RAC@ check u._fragment != null;
    }

    public static void fragment_ctor4() throws Exception {
        URI u = new URI("http", "example.org", "/p", "f");
        //-RAC@ check u._fragment != null;
    }

    public static void fragment_ctor5() throws Exception {
        URI u = new URI("http", "example.org", "/p", "q", "f");
        //-RAC@ check u._fragment != null;
    }

    public static void fragment_ctor7() throws Exception {
        URI u = new URI("http", "ui", "example.org", 80, "/p", "q", "f");
        //-RAC@ check u._fragment != null;
    }

    public static void nullArguments() throws Exception {
        URI a = new URI(null, "s", null);
        URI b = new URI("http", null, "/p", null);
        URI c = new URI("http", null, "/p", null, null);
        URI d = new URI("http", null, "h", -1, "/p", null, null);
    }

    public static void nullArguments_all() throws Exception {
        URI a = new URI(null, null, null);
        URI b = new URI(null, null, null, null);
        URI c = new URI(null, null, null, null, null);
        URI d = new URI(null, null, null, -1, null, null, null);
    }

    public static void guarded() throws Exception {
        URI u = URI.create("http://h/p");
        //@ check u.getHost() == u.getHost();
        if (u.getHost() != null) { String h = u.getHost(); }
        /*@ nullable */ String p = u.getPath();
        if (p != null) { int n = p.length(); }
        String ssp = u.getSchemeSpecificPart();
        String rawssp = u.getRawSchemeSpecificPart();
    }

    public static void wrong_ctor3() throws Exception {
        URI u = new URI("mailto", "a@example.org", "f");
        //@ check false;
    }

    public static void wrong_ctor4() throws Exception {
        URI u = new URI("http", "example.org", "/p", "f");
        //@ check false;
    }

    public static void wrong_ctor5() throws Exception {
        URI u = new URI("http", "example.org", "/p", "q", "f");
        //@ check false;
    }

    public static void wrong_ctor7() throws Exception {
        URI u = new URI("http", "ui", "example.org", 80, "/p", "q", "f");
        //@ check false;
    }

    public static void wrong_getScheme() throws Exception {
        /*@ nullable */ String s = URI.create("a").getScheme();
        //@ check s != null;
    }

    public static void wrong_getRawAuthority() throws Exception {
        /*@ nullable */ String s = URI.create("a").getRawAuthority();
        //@ check s != null;
    }

    public static void wrong_getAuthority() throws Exception {
        /*@ nullable */ String s = URI.create("a").getAuthority();
        //@ check s != null;
    }

    public static void wrong_getRawUserInfo() throws Exception {
        /*@ nullable */ String s = URI.create("a").getRawUserInfo();
        //@ check s != null;
    }

    public static void wrong_getUserInfo() throws Exception {
        /*@ nullable */ String s = URI.create("a").getUserInfo();
        //@ check s != null;
    }

    public static void wrong_getHost() throws Exception {
        /*@ nullable */ String s = URI.create("a").getHost();
        //@ check s != null;
    }

    public static void wrong_getRawQuery() throws Exception {
        /*@ nullable */ String s = URI.create("a").getRawQuery();
        //@ check s != null;
    }

    public static void wrong_getQuery() throws Exception {
        /*@ nullable */ String s = URI.create("a").getQuery();
        //@ check s != null;
    }

    public static void wrong_getRawFragment() throws Exception {
        /*@ nullable */ String s = URI.create("a").getRawFragment();
        //@ check s != null;
    }

    public static void wrong_getFragment() throws Exception {
        /*@ nullable */ String s = URI.create("a").getFragment();
        //@ check s != null;
    }

    public static void wrong_getRawPath() throws Exception {
        /*@ nullable */ String s = URI.create("mailto:a").getRawPath();
        //@ check s != null;
    }

    public static void wrong_getPath() throws Exception {
        /*@ nullable */ String s = URI.create("mailto:a").getPath();
        //@ check s != null;
    }
}
