import java.net.*;

public class TestProxySelector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setDefault(ProxySelector.of(null));
        wrong_setDefault_1(ProxySelector.of(null));
        wrong_setDefault_2(ProxySelector.of(null));
        select(ProxySelector.of(null), URI.create("http://localhost/"));
        wrong_select(ProxySelector.of(null), URI.create("http://localhost/"));
        System.out.println("DONE");
    }

    public static void setDefault(ProxySelector p) {
        ProxySelector.setDefault(p);
        /*@ nullable */ ProxySelector q = ProxySelector.getDefault();
        //@ check q == p;
        ProxySelector.setDefault(null);
        q = ProxySelector.getDefault();
        //@ check q == null;
    }

    public static void select(ProxySelector p, URI u) {
        java.util.List<Proxy> l = p.select(u);
        boolean b = l.isEmpty();
        //@ check !b;
    }

    public static void wrong_setDefault_1(ProxySelector p) {
        ProxySelector.setDefault(p);
        /*@ nullable */ ProxySelector q = ProxySelector.getDefault();
        //@ check q != p;
    }

    public static void wrong_setDefault_2(ProxySelector p) {
        ProxySelector.setDefault(p);
        /*@ nullable */ ProxySelector q = ProxySelector.getDefault();
        ProxySelector.setDefault(null);
        q = ProxySelector.getDefault();
        //@ check q != null;
    }

    public static void wrong_select(ProxySelector p, URI u) {
        java.util.List<Proxy> l = p.select(u);
        boolean b = l.isEmpty();
        //@ check b;
    }
}
