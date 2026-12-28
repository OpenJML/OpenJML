import java.net.*;

public class TestURIOperations {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        parseServerAuthority_host();
        parseServerAuthority_noAuthority();
        parseServerAuthority_changed();
        parseServerAuthority_throws();
        wrong_parseServerAuthority_host();
        wrong_parseServerAuthority_throws();
        normalize();
        relativize();
        relativize_given();
        toURL();
        wrong_normalize();
        wrong_relativize();
        wrong_toURL();
        System.out.println("DONE");
    }

    public static void parseServerAuthority_host() throws Exception {
        URI u = URI.create("http://h:80/p");
        if (u.getHost() != null) {
            /*@ nullable */ String h = u.getHost();
            int n = u.getPort();
            URI v = u.parseServerAuthority();
            //@ check v == u;
            //@ check u.getHost() == h & u.getPort() == n;
        }
    }

    public static void parseServerAuthority_noAuthority() throws Exception {
        URI u = URI.create("mailto:a");
        if (u.getRawAuthority() == null) {
            URI v = u.parseServerAuthority();
            //@ check v == u;
            //@ check u.getRawAuthority() == null;
        }
    }

    public static void parseServerAuthority_changed() throws Exception {
        URI u = URI.create("//@").resolve(URI.create("x"));
        /*@ nullable */ String s = u.getScheme();
        /*@ nullable */ String f = u.getRawFragment();
        int[] a = { 7 };
        URI v = u.parseServerAuthority();
        //@ check v == u;
        //@ check u.getRawAuthority() != null ==> u.getHost() != null;
        //@ check u.getScheme() == s & u.getRawFragment() == f;
        //@ check a[0] == 7;
    }

    public static void parseServerAuthority_throws() throws Exception {
        URI u = URI.create("http://a_b/p");
        /*@ nullable */ String a = u.getRawAuthority();
        boolean threw = false;
        try { u.parseServerAuthority(); } catch (URISyntaxException e) { threw = true; }
        //@ check threw ==> a != null & u.getHost() == null & u.getRawAuthority() == a;
    }

    public static void wrong_parseServerAuthority_host() throws Exception {
        URI u = URI.create("//@").resolve(URI.create("x"));
        /*@ nullable */ String h = u.getHost();
        u.parseServerAuthority();
        //@ check u.getHost() == h;
    }

    public static void wrong_parseServerAuthority_throws() throws Exception {
        URI u = URI.create("http://a_b/p");
        boolean threw = false;
        try { u.parseServerAuthority(); } catch (URISyntaxException e) { threw = true; }
        //@ check !threw;
    }

    public static void normalize() throws Exception {
        URI u = URI.create("http://h/a/../b?q#f");
        URI v = u.normalize();
        //@ check v.getScheme() == u.getScheme() & v.getHost() == u.getHost() & v.getPort() == u.getPort();
        //@ check v.getRawQuery() == u.getRawQuery() & v.getRawFragment() == u.getRawFragment();
        //@ check u.isOpaque() ==> v == u;
    }

    public static void relativize() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("http://h/a/b?q#f");
        URI w = u.relativize(v);
        //@ check w.getRawQuery() == v.getRawQuery() & w.getRawFragment() == v.getRawFragment();
        //@ check w != v ==> w.getScheme() == null & w.getRawAuthority() == null & w.getPort() == -1;
    }

    public static void relativize_given() throws Exception {
        URI u = URI.create("/a");
        URI v = URI.create("http://h/a/b");
        if (u.getScheme() == null && v.getScheme() != null) {
            URI w = u.relativize(v);
            //@ check w == v;
        }
    }

    public static void toURL() throws Exception {
        URI u = URI.create("a");
        boolean absolute = u.isAbsolute();
        boolean illegal = false;
        try { URL url = u.toURL(); } catch (IllegalArgumentException e) { illegal = true; } catch (MalformedURLException e) { }
        //@ check illegal == !absolute;
    }

    public static void wrong_normalize() throws Exception {
        URI u = URI.create("http://h/a/../b");
        URI v = u.normalize();
        //@ check v.getRawPath() == u.getRawPath();
    }

    public static void wrong_relativize() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("http://h/a/b");
        URI w = u.relativize(v);
        //@ check w == v;
    }

    public static void wrong_toURL() throws Exception {
        URI u = URI.create("a");
        boolean illegal = false;
        try { URL url = u.toURL(); } catch (IllegalArgumentException e) { illegal = true; } catch (MalformedURLException e) { }
        //@ check !illegal;
    }
}
