import java.net.http.*;
import java.net.*;
import java.time.Duration;
import java.util.Optional;
import java.util.concurrent.*;

public class TestHttpClient {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        defaults();
        getSetVersion();
        getSetRedirect();
        getSetTimeout(Duration.ofSeconds(1), Duration.ofSeconds(2));
        getSetOthers(new CookieManager(), new ForkJoinPool(1), ProxySelector.of(null), new MyAuthenticator());
        chained();
        badPriority(257);
        badTimeout(Duration.ZERO);
        ssl(HttpClient.newHttpClient());
        address(InetAddress.getLoopbackAddress());
        webSocket(HttpClient.newHttpClient());
        send(HttpClient.newHttpClient(), HttpRequest.newBuilder(URI.create("http://127.0.0.1:1/")).build(), HttpResponse.BodyHandlers.ofString());
        sendAsync(HttpClient.newHttpClient(), HttpRequest.newBuilder(URI.create("http://127.0.0.1:1/")).build(), HttpResponse.BodyHandlers.ofString());
        shutdown(HttpClient.newHttpClient());
        construct();
        System.out.println("DONE");
    }

    static class MyAuthenticator extends Authenticator { }

    static class MyClient extends HttpClient {
        @org.jmlspecs.annotation.SkipEsc public Optional<CookieHandler> cookieHandler() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public Optional<Duration> connectTimeout() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public Redirect followRedirects() { return Redirect.NEVER; }
        @org.jmlspecs.annotation.SkipEsc public Optional<ProxySelector> proxy() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public javax.net.ssl.SSLContext sslContext() { throw new UnsupportedOperationException(); }
        @org.jmlspecs.annotation.SkipEsc public javax.net.ssl.SSLParameters sslParameters() { throw new UnsupportedOperationException(); }
        @org.jmlspecs.annotation.SkipEsc public Optional<Authenticator> authenticator() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public HttpClient.Version version() { return Version.HTTP_2; }
        @org.jmlspecs.annotation.SkipEsc public Optional<Executor> executor() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public <T> HttpResponse<T> send(HttpRequest r, HttpResponse.BodyHandler<T> h) throws java.io.IOException { throw new java.io.IOException(); }
        @org.jmlspecs.annotation.SkipEsc public <T> CompletableFuture<HttpResponse<T>> sendAsync(HttpRequest r, HttpResponse.BodyHandler<T> h) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public <T> CompletableFuture<HttpResponse<T>> sendAsync(HttpRequest r, HttpResponse.BodyHandler<T> h, /*@ nullable */ HttpResponse.PushPromiseHandler<T> p) { return new CompletableFuture<>(); }
    }

    public static void defaults() throws Exception {
        HttpClient c = HttpClient.newHttpClient();
        HttpClient.Version v = c.version();
        HttpClient.Redirect r = c.followRedirects();
        //@ check v == HttpClient.Version.HTTP_2 & r == HttpClient.Redirect.NEVER;
        boolean a = c.cookieHandler().isPresent(), b = c.connectTimeout().isPresent(), p = c.proxy().isPresent();
        boolean u = c.authenticator().isPresent(), e = c.executor().isPresent();
        //@ check !a & !b & !p & !u & !e;
    }

    public static void getSetVersion() throws Exception {
        HttpClient.Builder b = HttpClient.newBuilder();
        b.version(HttpClient.Version.HTTP_1_1);
        HttpClient c = b.build();
        b.version(HttpClient.Version.HTTP_2);
        HttpClient d = b.build();
        HttpClient.Version v = c.version(), w = d.version();
        //@ check v == HttpClient.Version.HTTP_1_1 & w == HttpClient.Version.HTTP_2;
    }

    public static void getSetRedirect() throws Exception {
        HttpClient.Builder b = HttpClient.newBuilder();
        b.followRedirects(HttpClient.Redirect.ALWAYS);
        HttpClient c = b.build();
        b.followRedirects(HttpClient.Redirect.NORMAL);
        HttpClient d = b.build();
        HttpClient.Redirect v = c.followRedirects(), w = d.followRedirects();
        //@ check v == HttpClient.Redirect.ALWAYS & w == HttpClient.Redirect.NORMAL;
    }

    public static void getSetTimeout(Duration s, Duration t) throws Exception {
        if (s.isNegative() || s.isZero() || t.isNegative() || t.isZero()) return;
        HttpClient.Builder b = HttpClient.newBuilder();
        b.connectTimeout(s);
        HttpClient c = b.build();
        b.connectTimeout(t);
        HttpClient d = b.build();
        Duration v = c.connectTimeout().get(), w = d.connectTimeout().get();
        //@ check v == s & w == t;
    }

    public static void getSetOthers(CookieHandler h, Executor x, ProxySelector p, Authenticator a) throws Exception {
        HttpClient.Builder b = HttpClient.newBuilder();
        b.cookieHandler(h);
        b.executor(x);
        b.proxy(p);
        b.authenticator(a);
        HttpClient c = b.build();
        CookieHandler h1 = c.cookieHandler().get();
        Executor x1 = c.executor().get();
        ProxySelector p1 = c.proxy().get();
        Authenticator a1 = c.authenticator().get();
        //@ check h1 == h & x1 == x & p1 == p & a1 == a;
    }

    public static void chained() throws Exception {
        HttpClient.Builder b = HttpClient.newBuilder();
        HttpClient.Builder c = b.priority(5).version(HttpClient.Version.HTTP_1_1);
        HttpClient.Version v = c.build().version();
        //@ check c == b & v == HttpClient.Version.HTTP_1_1;
    }

    public static void badPriority(int n) throws Exception {
        if (1 <= n && n <= 256) return;
        HttpClient.Builder b = HttpClient.newBuilder();
        boolean t = false;
        try { b.priority(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void badTimeout(Duration d) throws Exception {
        if (!d.isZero() && !d.isNegative()) return;
        HttpClient.Builder b = HttpClient.newBuilder();
        boolean t = false;
        try { b.connectTimeout(d); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void ssl(HttpClient c) throws Exception {
        javax.net.ssl.SSLContext x = c.sslContext();
        javax.net.ssl.SSLParameters p = c.sslParameters();
        HttpClient.Builder b = HttpClient.newBuilder();
        HttpClient.Builder d = b.sslContext(x).sslParameters(p);
        //@ check d == b;
    }

    public static void address(InetAddress a) throws Exception {
        HttpClient.Builder b = HttpClient.newBuilder();
        HttpClient.Builder c = b;
        try { c = b.localAddress(a); } catch (UnsupportedOperationException e) { }
        //@ check c == b;
    }

    public static void webSocket(HttpClient c) throws Exception {
        try {
            WebSocket.Builder b = c.newWebSocketBuilder();
            //@ check b != null;
        } catch (UnsupportedOperationException e) { }
    }

    public static void send(HttpClient c, HttpRequest r, HttpResponse.BodyHandler<String> h) throws Exception {
        boolean t = false, u = false;
        try { HttpResponse<String> s = c.send(r, h); u = true; } catch (java.io.IOException | InterruptedException | RuntimeException e) { t = true; }
        //@ check t | u;
    }

    public static void sendAsync(HttpClient c, HttpRequest r, HttpResponse.BodyHandler<String> h) throws Exception {
        try {
            CompletableFuture<HttpResponse<String>> a = c.sendAsync(r, h);
            CompletableFuture<HttpResponse<String>> b = c.sendAsync(r, h, null);
            //@ check a != null & b != null;
        } catch (RuntimeException e) { }
    }

    public static void shutdown(HttpClient c) throws Exception {
        c.shutdown();
        try { c.awaitTermination(Duration.ofMillis(1)); } catch (InterruptedException e) { }
        c.shutdownNow();
        boolean b = c.isTerminated();
        c.close();
        //@ check c != null;
    }

    public static void construct() throws Exception {
        HttpClient c = new MyClient();
        boolean b = c.isTerminated();
        //@ check c instanceof MyClient;
    }
}
