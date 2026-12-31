import java.net.*;

public class TestURLStreamHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        callProtected(new Handler());
        wrong_callProtected(new Handler());
        oldSetURL(new URL("http://a/b"));
        System.out.println("DONE");
    }

    static class Setter extends URLStreamHandler {
        public Setter() { }
        protected URLConnection openConnection(URL u) throws java.io.IOException { throw new java.io.IOException(); }
        public void set(URL u) { setURL(u, "http", "h", 80, "/f", null); }
    }

    abstract static class Opener extends URLStreamHandler {
        public Opener() { }

        public void open(URL u) throws java.io.IOException {
            URLConnection c = openConnection(u);
            //@ check c != null;
        }
    }

    // Calls the protected methods
    static class Handler extends URLStreamHandler {
        public Handler() { }

        protected URLConnection openConnection(URL u) throws java.io.IOException { return new URL("http://a.b/c").openConnection(); }

        public void query(URL u, URL v) {
            int p = getDefaultPort();
            //@ check p == getDefaultPort();
            boolean e = equals(u, v), f = sameFile(u, v), h = hostsEqual(u, v);
            int n = hashCode(u);
            /*@ nullable */ InetAddress a = getHostAddress(u);
            String s = toExternalForm(u);
            //@ check s != null;
        }

        public void change(URL u) {
            parseURL(u, "b", 0, 1);
            setURL(u, "http", "127.0.0.1", 80, null, null, "/a", null, null);
        }

        public void open(URL u) throws java.io.IOException {
            URLConnection c = openConnection(u);
            //@ check c != null;
            try {
                c = openConnection(u, Proxy.NO_PROXY);
            } catch (UnsupportedOperationException e) { }
            boolean thrown = false;
            try {
                c = openConnection(u, null);
            } catch (IllegalArgumentException e) {
                thrown = true;
            } catch (java.io.IOException | UnsupportedOperationException e) {
                thrown = true;
            }
            //@ check thrown;
        }
    }

    public static void callProtected(Handler h) throws java.io.IOException {
        URL u = new URL(null, "http://127.0.0.1/c", h);
        h.query(u, u);
        h.change(u);
        //@ check u != null;
    }

    public static void wrong_callProtected(Handler h) throws java.io.IOException {
        URL u = new URL(null, "http://127.0.0.1/c", h);
        h.query(u, u);
        h.change(u);
        //@ check u == null;
    }

    public static void oldSetURL(URL u) throws java.io.IOException {
        boolean t = false;
        try { new Setter().set(u); } catch (SecurityException | IllegalArgumentException e) { t = true; } // u has another handler
        //@ check u != null;
    }
}
