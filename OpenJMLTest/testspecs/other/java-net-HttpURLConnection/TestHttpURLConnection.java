import java.net.*;

public class TestHttpURLConnection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        redirects((HttpURLConnection) new URL("http://a.b/c").openConnection());
        wrong_redirects_1((HttpURLConnection) new URL("http://a.b/c").openConnection());
        wrong_redirects_2((HttpURLConnection) new URL("http://a.b/c").openConnection());
        method((HttpURLConnection) new URL("http://a.b/c").openConnection(), "PUT");
        wrong_method((HttpURLConnection) new URL("http://a.b/c").openConnection(), "PUT");
        streaming((HttpURLConnection) new URL("http://a.b/c").openConnection());
        wrong_streaming((HttpURLConnection) new URL("http://a.b/c").openConnection());
        chunked((HttpURLConnection) new URL("http://a.b/c").openConnection());
        wrong_chunked((HttpURLConnection) new URL("http://a.b/c").openConnection());
        response(answered());
        wrong_response(answered());
        permission((HttpURLConnection)new URL("http://127.0.0.1/c").openConnection(), new Authenticator() { });
        wrong_permission((HttpURLConnection)new URL("http://127.0.0.1/c").openConnection(), new Authenticator() { });
        getSetInstanceFollowRedirects((HttpURLConnection)new URL("http://localhost/").openConnection(), true, false);
        getSetRequestMethod((HttpURLConnection)new URL("http://localhost/").openConnection(), "HEAD", "PUT");
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        headerDate(null, 0);
    }

    // Calls the protected constructor
    abstract static class MyConnection extends HttpURLConnection {
        public MyConnection(URL u) {
            super(u);
            //-RAC@ check !connected & responseCode == -1;
        }
    }

    // A connection to a server that answers one request
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static HttpURLConnection answered() throws java.io.IOException {
        ServerSocket s = new ServerSocket(0, 5, InetAddress.getLoopbackAddress());
        Thread t = new Thread(() -> {
            try (Socket c = s.accept()) {
                c.getInputStream().read(new byte[1000]);
                c.getOutputStream().write("HTTP/1.0 404 Not Found\r\nContent-Length: 0\r\n\r\n".getBytes());
            } catch (java.io.IOException e) { }
        });
        t.setDaemon(true);
        t.start();
        return (HttpURLConnection)new URL("http", s.getInetAddress().getHostAddress(), s.getLocalPort(), "/a").openConnection(Proxy.NO_PROXY);
    }

    public static void redirects(HttpURLConnection c) throws java.io.IOException {
        c.setInstanceFollowRedirects(false);
        //@ check !c.getInstanceFollowRedirects();
        boolean b = HttpURLConnection.getFollowRedirects();
        HttpURLConnection.setFollowRedirects(!b);
        //@ check HttpURLConnection.getFollowRedirects() != b;
    }

    public static void method(HttpURLConnection c, String m) throws java.io.IOException {
        c.setRequestMethod(m);
        //@ check c.getRequestMethod() == m;
        boolean p = c.usingProxy();
        c.disconnect();
    }

    public static void streaming(HttpURLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected & c.chunkLength == -1 & c.fixedContentLength == -1 & c.fixedContentLengthLong == -1;
        c.setFixedLengthStreamingMode(5);
        boolean thrown = false;
        try { c.setFixedLengthStreamingMode(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void chunked(HttpURLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected & c.chunkLength == -1 & c.fixedContentLength == -1 & c.fixedContentLengthLong == -1;
        c.setChunkedStreamingMode(0);
        boolean thrown = false;
        try { c.setFixedLengthStreamingMode(5L); } catch (IllegalStateException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_redirects_1(HttpURLConnection c) throws java.io.IOException {
        c.setInstanceFollowRedirects(false);
        //@ check c.getInstanceFollowRedirects();
    }

    public static void wrong_redirects_2(HttpURLConnection c) throws java.io.IOException {
        c.setInstanceFollowRedirects(false);
        boolean b = HttpURLConnection.getFollowRedirects();
        HttpURLConnection.setFollowRedirects(!b);
        //@ check HttpURLConnection.getFollowRedirects() == b;
    }

    public static void wrong_method(HttpURLConnection c, String m) throws java.io.IOException {
        c.setRequestMethod(m);
        //@ check c.getRequestMethod() != m;
        boolean p = c.usingProxy();
        c.disconnect();
    }

    public static void wrong_streaming(HttpURLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected & c.chunkLength == -1 & c.fixedContentLength == -1 & c.fixedContentLengthLong == -1;
        c.setFixedLengthStreamingMode(5);
        boolean thrown = false;
        try { c.setFixedLengthStreamingMode(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_chunked(HttpURLConnection c) throws java.io.IOException {
        //-RAC@ assume !c.connected & c.chunkLength == -1 & c.fixedContentLength == -1 & c.fixedContentLengthLong == -1;
        c.setChunkedStreamingMode(0);
        boolean thrown = false;
        try { c.setFixedLengthStreamingMode(5L); } catch (IllegalStateException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void response(HttpURLConnection c) throws java.io.IOException {
        int n = c.getResponseCode();
        /*@ nullable */ String m = c.getResponseMessage(), k = c.getHeaderFieldKey(1), v = c.getHeaderField(1);
        /*@ nullable */ java.io.InputStream s = c.getErrorStream();
        //@ check c != null;
    }

    public static void permission(HttpURLConnection c, Authenticator a) throws java.io.IOException {
        /*@ nullable */ java.security.Permission p = c.getPermission();
        c.setAuthenticator(a);
        //@ check a != null;
    }

    public static void wrong_response(HttpURLConnection c) throws java.io.IOException {
        int n = c.getResponseCode();
        /*@ nullable */ String m = c.getResponseMessage(), k = c.getHeaderFieldKey(1), v = c.getHeaderField(1);
        /*@ nullable */ java.io.InputStream s = c.getErrorStream();
        //@ check c == null;
    }

    public static void wrong_permission(HttpURLConnection c, Authenticator a) throws java.io.IOException {
        /*@ nullable */ java.security.Permission p = c.getPermission();
        c.setAuthenticator(a);
        //@ check a == null;
    }

    public static void getSetInstanceFollowRedirects(HttpURLConnection x, boolean a, boolean b) throws java.io.IOException {
        boolean p = x.getInstanceFollowRedirects();
        x.setInstanceFollowRedirects(a);
        boolean q = x.getInstanceFollowRedirects();
        x.setInstanceFollowRedirects(b);
        boolean r = x.getInstanceFollowRedirects();
        x.setInstanceFollowRedirects(q);
        boolean s = x.getInstanceFollowRedirects();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetRequestMethod(HttpURLConnection x, String a, String b) throws java.io.IOException {
        String p = x.getRequestMethod();
        x.setRequestMethod(a);
        String q = x.getRequestMethod();
        x.setRequestMethod(b);
        String r = x.getRequestMethod();
        x.setRequestMethod(q);
        String s = x.getRequestMethod();
        //@ check q == a & r == b & s == a;
    }

    public static void headerDate(HttpURLConnection c, long d) throws java.io.IOException {
        long r = c.getHeaderFieldDate("Date", d);
        //@ check Long.MIN_VALUE <= r;
    }
}
