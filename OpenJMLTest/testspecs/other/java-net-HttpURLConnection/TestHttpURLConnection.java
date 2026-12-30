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
        System.out.println("DONE");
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
}
