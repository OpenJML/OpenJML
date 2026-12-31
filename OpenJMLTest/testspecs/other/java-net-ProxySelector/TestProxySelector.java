import java.net.*;

public class TestProxySelector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setDefault(ProxySelector.of(null));
        wrong_setDefault_1(ProxySelector.of(null));
        wrong_setDefault_2(ProxySelector.of(null));
        select(ProxySelector.of(null), URI.create("http://localhost/"));
        wrong_select(ProxySelector.of(null), URI.create("http://localhost/"));
        failed(new Direct(), URI.create("http://localhost/"), new InetSocketAddress(80));
        wrong_failed(new Direct(), URI.create("http://localhost/"), new InetSocketAddress(80));
        System.out.println("DONE");
    }

    static class Direct extends ProxySelector {
        public Direct() { }

        @org.jmlspecs.annotation.SkipEsc
        public java.util.List<Proxy> select(URI uri) { return java.util.List.of(Proxy.NO_PROXY); }

        public void connectFailed(URI uri, SocketAddress sa, java.io.IOException ioe) { }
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

    public static void failed(ProxySelector p, URI u, SocketAddress a) {
        p.connectFailed(u, a, new java.io.IOException());
        java.util.List<Proxy> l = p.select(u);
        boolean b = l.isEmpty();
        //@ check !b;
    }

    public static void wrong_failed(ProxySelector p, URI u, SocketAddress a) {
        p.connectFailed(u, a, new java.io.IOException());
        java.util.List<Proxy> l = p.select(u);
        boolean b = l.isEmpty();
        //@ check b;
    }
}
