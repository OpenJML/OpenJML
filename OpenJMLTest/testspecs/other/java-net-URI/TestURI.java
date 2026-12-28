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
        components();
        relations();
        decodedAuthority();
        decodedUserInfo();
        decodedPath();
        decodedQuery();
        decodedFragment();
        fragmentArgument();
        wrong_isAbsolute();
        wrong_isOpaque();
        wrong_getPort();
        wrong_hostOfAuthority();
        wrong_rawIsDecoded();
        parseServerAuthority_host();
        parseServerAuthority_noAuthority();
        parseServerAuthority_changed();
        parseServerAuthority_throws();
        wrong_parseServerAuthority_host();
        wrong_parseServerAuthority_throws();
        string();
        schemeSpecificPart();
        create_throws();
        normalize();
        resolve_given();
        resolve_fragment();
        resolve_authority();
        resolve_absolutePath();
        resolve_string();
        relativize();
        relativize_given();
        toURL();
        equality();
        compareTo_null();
        wrong_string();
        wrong_create_throws();
        wrong_normalize();
        wrong_resolve();
        wrong_resolve_path();
        wrong_relativize();
        wrong_toURL();
        wrong_equals();
        wrong_equals_sameComponents();
        wrong_compareTo();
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

    public static void components() throws Exception {
        URI u = URI.create("http://ui@h:80/p?q#f");
        //@ check u.getScheme() == u.getScheme() & u.getHost() == u.getHost() & u.getPort() == u.getPort();
        //@ check u.getRawAuthority() == u.getRawAuthority() & u.getRawUserInfo() == u.getRawUserInfo();
        //@ check u.getRawPath() == u.getRawPath() & u.getRawQuery() == u.getRawQuery() & u.getRawFragment() == u.getRawFragment();
        //-RAC@ check u.getScheme() == u._scheme & u.getHost() == u._host & u.getPort() == u._port;
        //-RAC@ check u.getRawAuthority() == u._rawAuthority & u.getRawUserInfo() == u._rawUserInfo;
        //-RAC@ check u.getRawPath() == u._rawPath & u.getRawQuery() == u._rawQuery & u.getRawFragment() == u._rawFragment;
        //@ check u.isAbsolute() == (u.getScheme() != null);
        //@ check u.isOpaque() == (u.getRawPath() == null);
        //@ check u.getPort() >= -1;
    }

    public static void relations() throws Exception {
        URI u = URI.create("mailto:a");
        //@ check u.getHost() == null ==> u.getRawUserInfo() == null & u.getPort() == -1;
        //@ check u.getHost() != null ==> u.getRawAuthority() != null;
        //@ check u.isOpaque() ==> u.isAbsolute() & u.getRawAuthority() == null & u.getRawQuery() == null;
    }

    public static void decodedAuthority() throws Exception {
        URI u = URI.create("http://u%20i@h:80/p%20q?q%20q#f%20f");
        /*@ nullable */ String s1 = u.getAuthority();
        /*@ nullable */ String s2 = u.getAuthority();
        //@ check (s1 == null) == (u.getRawAuthority() == null);
        //@ check s1 != null ==> s1.equals(s2);
    }

    public static void decodedUserInfo() throws Exception {
        URI u = URI.create("http://u%20i@h:80/p%20q?q%20q#f%20f");
        /*@ nullable */ String s1 = u.getUserInfo();
        /*@ nullable */ String s2 = u.getUserInfo();
        //@ check (s1 == null) == (u.getRawUserInfo() == null);
        //@ check s1 != null ==> s1.equals(s2);
    }

    public static void decodedPath() throws Exception {
        URI u = URI.create("http://u%20i@h:80/p%20q?q%20q#f%20f");
        /*@ nullable */ String s1 = u.getPath();
        /*@ nullable */ String s2 = u.getPath();
        //@ check (s1 == null) == (u.getRawPath() == null);
        //@ check s1 != null ==> s1.equals(s2);
    }

    public static void decodedQuery() throws Exception {
        URI u = URI.create("http://u%20i@h:80/p%20q?q%20q#f%20f");
        /*@ nullable */ String s1 = u.getQuery();
        /*@ nullable */ String s2 = u.getQuery();
        //@ check (s1 == null) == (u.getRawQuery() == null);
        //@ check s1 != null ==> s1.equals(s2);
    }

    public static void decodedFragment() throws Exception {
        URI u = URI.create("http://u%20i@h:80/p%20q?q%20q#f%20f");
        /*@ nullable */ String s1 = u.getFragment();
        /*@ nullable */ String s2 = u.getFragment();
        //@ check (s1 == null) == (u.getRawFragment() == null);
        //@ check s1 != null ==> s1.equals(s2);
    }

    public static void fragmentArgument() throws Exception {
        /*@ nullable */ String s = new URI("mailto", "a", "f").getFragment();
        //@ check s != null;
    }

    public static void wrong_isAbsolute() throws Exception {
        URI u = URI.create("a");
        //@ check u.isAbsolute();
    }

    public static void wrong_isOpaque() throws Exception {
        URI u = URI.create("a");
        //@ check u.isOpaque();
    }

    public static void wrong_getPort() throws Exception {
        URI u = URI.create("a");
        //@ check u.getPort() != -1;
    }

    public static void wrong_hostOfAuthority() throws Exception {
        URI u = URI.create("http://a_b:x/p");
        //@ check u.getRawAuthority() != null ==> u.getHost() != null;
    }

    public static void wrong_rawIsDecoded() throws Exception {
        URI u = URI.create("/a%20b");
        /*@ nullable */ String s = u.getPath();
        //@ check s != null ==> s.equals(u.getRawPath());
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

    public static void string() throws Exception {
        String s = "http://h/p";
        URI u = URI.create(s);
        String t = u.toString();
        //@ check t.equals(s);
        URI v = new URI(s);
        String w = v.toString();
        //@ check w.equals(s);
        //@ check u != v;
        String a = u.toASCIIString();
        //@ check a != null;
    }

    public static void schemeSpecificPart() throws Exception {
        URI u = URI.create("mailto:a%20b");
        String s1 = u.getSchemeSpecificPart();
        String s2 = u.getSchemeSpecificPart();
        //@ check s1.equals(s2);
        String r1 = u.getRawSchemeSpecificPart();
        String r2 = u.getRawSchemeSpecificPart();
        //@ check r1.equals(r2);
    }

    public static void create_throws() throws Exception {
        boolean threw = false;
        try { URI.create(":"); } catch (IllegalArgumentException e) { threw = true; }
        boolean threw2 = false;
        try { new URI(":"); } catch (URISyntaxException e) { threw2 = true; }
        //@ check threw == threw2;
    }

    public static void normalize() throws Exception {
        URI u = URI.create("http://h/a/../b?q#f");
        URI v = u.normalize();
        //@ check v.getScheme() == u.getScheme() & v.getHost() == u.getHost() & v.getPort() == u.getPort();
        //@ check v.getRawQuery() == u.getRawQuery() & v.getRawFragment() == u.getRawFragment();
        //@ check u.isOpaque() ==> v == u;
    }

    public static void resolve_given() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("mailto:b");
        if (v.getScheme() != null) {
            URI w = u.resolve(v);
            //@ check w == v;
        }
    }

    public static void resolve_fragment() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("#f");
        if (!u.isOpaque() && v.getScheme() == null && v.getRawAuthority() == null) {
            /*@ nullable */ String p = v.getRawPath(); /*@ nullable */ String f = v.getRawFragment();
            if (p != null && p.length() == 0 && v.getRawQuery() == null && f != null) {
                URI w = u.resolve(v);
                //@ check w.getHost() == u.getHost() & w.getRawPath() == u.getRawPath();
                //@ check w.getRawFragment() != null && w.getRawFragment().equals(f);
            }
        }
    }

    public static void resolve_authority() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("//g/b?q");
        if (!u.isOpaque() && v.getScheme() == null && v.getRawAuthority() != null) {
            URI w = u.resolve(v);
            //@ check w.getScheme() == u.getScheme() & w.getHost() == v.getHost();
            //@ check w.getRawPath() == v.getRawPath() & w.getRawQuery() == v.getRawQuery();
            //@ check w != u & w != v;
        }
    }

    public static void resolve_absolutePath() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("/b?q");
        /*@ nullable */ String p = v.getRawPath();
        if (!u.isOpaque() && v.getScheme() == null && v.getRawAuthority() == null && p != null && p.length() > 0 && p.charAt(0) == '/') {
            URI w = u.resolve(v);
            //@ check w.getHost() == u.getHost() & w.getRawPath() == p;
        }
    }

    public static void resolve_string() throws Exception {
        URI u = URI.create("mailto:a");
        URI w = u.resolve("b");
        String s = w.toString();
        //@ check u.isOpaque() ==> s.equals("b");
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

    public static void equality() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("HTTP://H/p");
        //@ check u.equals(u) & !u.equals(null) & !u.equals("http://h/p");
        //@ check u.equals(v) ==> u.hashCode() == v.hashCode() & u.getPort() == v.getPort();
        //@ check (u.compareTo(v) == 0) == u.equals(v);
        //@ check u.compareTo(u) == 0;
    }

    public static void compareTo_null() throws Exception {
        URI u = URI.create("a");
        boolean threw = false;
        try { u.compareTo(null); } catch (NullPointerException e) { threw = true; }
        //@ check threw;
    }

    public static void wrong_string() throws Exception {
        URI u = URI.create("a");
        String s = u.toString();
        //@ check s.equals("b");
    }

    public static void wrong_create_throws() throws Exception {
        boolean threw = false;
        try { URI.create(":"); } catch (IllegalArgumentException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_normalize() throws Exception {
        URI u = URI.create("http://h/a/../b");
        URI v = u.normalize();
        //@ check v.getRawPath() == u.getRawPath();
    }

    public static void wrong_resolve() throws Exception {
        URI u = URI.create("http://h/a");
        URI v = URI.create("b");
        URI w = u.resolve(v);
        //@ check w == v;
    }

    public static void wrong_resolve_path() throws Exception {
        URI u = URI.create("http://h/a/c");
        URI v = URI.create("b");
        URI w = u.resolve(v);
        //@ check w.getRawPath() == v.getRawPath();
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

    public static void wrong_equals() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("http://h/q");
        //@ check u.equals(v);
    }

    public static void wrong_equals_sameComponents() throws Exception {
        URI u = URI.create("http://h/p");
        URI v = URI.create("HTTP://H/p");
        /*@ nullable */ String h = u.getHost();
        //@ check u.equals(v) & h != null ==> h.equals(v.getHost());
    }

    public static void wrong_compareTo() throws Exception {
        URI u = URI.create("a");
        URI v = URI.create("b");
        //@ check u.compareTo(v) == 0;
    }
}
