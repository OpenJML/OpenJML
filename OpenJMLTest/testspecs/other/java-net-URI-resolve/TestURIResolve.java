import java.net.*;

public class TestURIResolve {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        resolve_given();
        resolve_fragment();
        resolve_authority();
        resolve_absolutePath();
        resolve_string();
        wrong_resolve();
        wrong_resolve_path();
        System.out.println("DONE");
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
}
