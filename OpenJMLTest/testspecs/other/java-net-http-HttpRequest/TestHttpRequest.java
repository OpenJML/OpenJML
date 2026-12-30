import java.net.http.*;
import java.net.URI;
import java.time.Duration;
import java.nio.ByteBuffer;
import java.util.Optional;
import java.util.concurrent.Flow;

public class TestHttpRequest {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        defaults(URI.create("http://a.b/"));
        getSetURI(URI.create("http://a.b/"), URI.create("https://c.d/"));
        getSetMethod(URI.create("http://a.b/"), HttpRequest.BodyPublishers.noBody());
        methods(URI.create("http://a.b/"), HttpRequest.BodyPublishers.noBody());
        otherMethod(URI.create("http://a.b/"), HttpRequest.BodyPublishers.noBody());
        getSetOthers(URI.create("http://a.b/"), Duration.ofSeconds(1), Duration.ofSeconds(2));
        copy(URI.create("http://a.b/"));
        headers(HttpRequest.newBuilder(URI.create("http://a.b/")));
        getHeaders(HttpRequest.newBuilder(URI.create("http://a.b/")).header("a", "b").build());
        equality(HttpRequest.newBuilder(URI.create("http://a.b/")).build());
        badHeaders(HttpRequest.newBuilder());
        badMethod(HttpRequest.newBuilder(), HttpRequest.BodyPublishers.noBody());
        badTimeout(HttpRequest.newBuilder(), Duration.ZERO);
        badURI(URI.create("ftp://a.b/"));
        noURI();
        filtered(HttpRequest.newBuilder(URI.create("http://a.b/")).build());
        construct();
        lengths(new byte[4], HttpRequest.BodyPublishers.noBody());
        strings();
        otherBodies(java.util.List.of(new byte[1]), java.nio.file.Path.of("Makefile"));
        concat(HttpRequest.BodyPublishers.noBody());
        badLength(HttpRequest.BodyPublishers.noBody(), 0);
        badRange(new byte[4]);
        System.out.println("DONE");
    }

    static class MyRequest extends HttpRequest {
        @org.jmlspecs.annotation.SkipEsc public Optional<BodyPublisher> bodyPublisher() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public String method() { return "GET"; }
        @org.jmlspecs.annotation.SkipEsc public Optional<Duration> timeout() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public boolean expectContinue() { return false; }
        @org.jmlspecs.annotation.SkipEsc public URI uri() { return URI.create("http://a.b/"); }
        @org.jmlspecs.annotation.SkipEsc public Optional<HttpClient.Version> version() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public HttpHeaders headers() { return HttpHeaders.of(java.util.Map.of(), (x, y) -> true); }
    }

    public static void defaults(URI u) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        HttpRequest.Builder b = HttpRequest.newBuilder();
        b.uri(u);
        HttpRequest r = b.build();
        URI v = r.uri();
        String m = r.method();
        boolean e = r.expectContinue(), t = r.timeout().isPresent(), w = r.version().isPresent(), p = r.bodyPublisher().isPresent();
        //@ check v == u & m == "GET" & !e & !t & !w & !p;
    }

    public static void getSetURI(URI u, URI v) throws Exception {
        //@ assume HttpRequest.supportedURI(u) && HttpRequest.supportedURI(v);
        HttpRequest.Builder b = HttpRequest.newBuilder(u);
        HttpRequest r = b.build();
        b.uri(v);
        HttpRequest s = b.build();
        URI x = r.uri(), y = s.uri();
        //@ check x == u & y == v;
    }

    public static void getSetMethod(URI u, HttpRequest.BodyPublisher p) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        HttpRequest.Builder b = HttpRequest.newBuilder(u);
        b.POST(p);
        HttpRequest r = b.build();
        b.DELETE();
        HttpRequest s = b.build();
        String m = r.method(), n = s.method();
        HttpRequest.BodyPublisher q = r.bodyPublisher().get();
        boolean z = s.bodyPublisher().isPresent();
        //@ check m == "POST" & n == "DELETE" & q == p & !z;
    }

    public static void methods(URI u, HttpRequest.BodyPublisher p) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        HttpRequest.Builder b = HttpRequest.newBuilder(u);
        String m = b.PUT(p).build().method();
        String n = b.GET().build().method();
        String k = b.HEAD().build().method();
        //@ check m == "PUT" & n == "GET" & k == "HEAD";
    }

    public static void otherMethod(URI u, HttpRequest.BodyPublisher p) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        HttpRequest.Builder b = HttpRequest.newBuilder(u);
        try {
            b.method("PATCH", p);
            String m = b.build().method();
            //@ check m == "PATCH";
        } catch (IllegalArgumentException e) { }
    }

    public static void getSetOthers(URI u, Duration s, Duration t) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        if (s.isNegative() || s.isZero() || t.isNegative() || t.isZero()) return;
        HttpRequest.Builder b = HttpRequest.newBuilder(u);
        HttpRequest q = b.timeout(s).expectContinue(true).version(HttpClient.Version.HTTP_1_1).build();
        HttpRequest r = b.timeout(t).expectContinue(false).version(HttpClient.Version.HTTP_2).build();
        Duration d = q.timeout().get(), e = r.timeout().get();
        boolean f = q.expectContinue(), g = r.expectContinue();
        HttpClient.Version v = q.version().get(), w = r.version().get();
        //@ check d == s & e == t & f & !g & v == HttpClient.Version.HTTP_1_1 & w == HttpClient.Version.HTTP_2;
    }

    public static void copy(URI u) throws Exception {
        //@ assume HttpRequest.supportedURI(u);
        HttpRequest.Builder b = HttpRequest.newBuilder(u).DELETE();
        HttpRequest.Builder c = b.copy();
        b.GET();
        String m = b.build().method(), n = c.build().method();
        //@ check c != b & m == "GET" & n == "DELETE";
    }

    public static void headers(HttpRequest.Builder b) throws Exception {
        HttpRequest.Builder c = b, d = b, e = b;
        try { c = b.header("a", "b"); d = b.setHeader("a", "c"); e = b.headers("d", "e", "f", "g"); } catch (IllegalArgumentException x) { }
        //@ check c == b & d == b & e == b;
    }

    public static void getHeaders(HttpRequest r) throws Exception {
        HttpHeaders h = r.headers();
        //@ check h != null;
    }

    public static void equality(HttpRequest r) throws Exception {
        boolean e = r.equals(r), f = r.equals("a"), g = r.equals(null);
        int h = r.hashCode();
        int k = r.hashCode();
        //@ check e & !f & !g & h == k;
    }

    public static void badHeaders(HttpRequest.Builder b) throws Exception {
        boolean t = false, u = false;
        try { b.headers("a", "b", "c"); } catch (IllegalArgumentException e) { t = true; }
        try { b.headers(); } catch (IllegalArgumentException e) { u = true; }
        //@ check t & u;
    }

    public static void badMethod(HttpRequest.Builder b, HttpRequest.BodyPublisher p) throws Exception {
        boolean t = false, u = false;
        try { b.method("", p); } catch (IllegalArgumentException e) { t = true; }
        try { b.method("CONNECT", p); } catch (IllegalArgumentException e) { u = true; }
        //@ check t & u;
    }

    public static void badTimeout(HttpRequest.Builder b, Duration d) throws Exception {
        if (!d.isZero() && !d.isNegative()) return;
        boolean t = false;
        try { b.timeout(d); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badURI(URI u) throws Exception {
        //@ assume !HttpRequest.supportedURI(u);
        boolean t = false, v = false;
        try { HttpRequest.newBuilder(u); } catch (IllegalArgumentException e) { t = true; }
        HttpRequest.Builder b = HttpRequest.newBuilder();
        try { b.uri(u); } catch (IllegalArgumentException e) { v = true; }
        //@ check t & v;
    }

    public static void noURI() throws Exception {
        boolean t = false;
        try { HttpRequest.newBuilder().build(); } catch (IllegalStateException e) { t = true; }
        //@ check t;
    }

    public static void filtered(HttpRequest r) throws Exception {
        try {
            HttpRequest.Builder b = HttpRequest.newBuilder(r, (x, y) -> true);
            //@ check b != null;
        } catch (RuntimeException e) { }
    }

    public static void construct() throws Exception {
        HttpRequest r = new MyRequest();
        //@ check r instanceof MyRequest;
    }

    public static void lengths(byte[] a, Flow.Publisher<ByteBuffer> p) throws Exception {
        if (a.length < 4) return;
        long n = HttpRequest.BodyPublishers.ofByteArray(a).contentLength();
        long m = HttpRequest.BodyPublishers.ofByteArray(a, 1, 2).contentLength();
        long z = HttpRequest.BodyPublishers.noBody().contentLength();
        long k = HttpRequest.BodyPublishers.fromPublisher(p, 7).contentLength();
        long u = HttpRequest.BodyPublishers.fromPublisher(p).contentLength();
        //@ check n == a.length & m == 2 & z == 0 & k == 7 & u < 0;
    }

    public static void strings() throws Exception {
        long n = HttpRequest.BodyPublishers.ofString("abc").contentLength();
        long m = HttpRequest.BodyPublishers.ofString("abc", java.nio.charset.StandardCharsets.UTF_8).contentLength();
        //@ check n >= 3 & m >= 0;
    }

    public static void otherBodies(java.util.List<byte[]> l, java.nio.file.Path f) throws Exception {
        long n = HttpRequest.BodyPublishers.ofByteArrays(l).contentLength();
        long k = HttpRequest.BodyPublishers.ofInputStream(() -> new java.io.ByteArrayInputStream(new byte[1])).contentLength();
        long m = 0;
        try { m = HttpRequest.BodyPublishers.ofFile(f).contentLength(); } catch (java.io.FileNotFoundException | java.io.UncheckedIOException e) { }
        //@ check n < 0 & k < 0 & m >= 0;
    }

    public static void concat(HttpRequest.BodyPublisher p) throws Exception {
        long n = HttpRequest.BodyPublishers.concat().contentLength();
        HttpRequest.BodyPublisher q = HttpRequest.BodyPublishers.concat(p, p);
        //@ check n == 0 & q != null;
    }

    public static void badLength(Flow.Publisher<ByteBuffer> p, long n) throws Exception {
        if (n > 0) return;
        boolean t = false;
        try { HttpRequest.BodyPublishers.fromPublisher(p, n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badRange(byte[] a) throws Exception {
        if (a.length != 4) return;
        boolean t = false;
        try { HttpRequest.BodyPublishers.ofByteArray(a, 3, 2); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }
}
