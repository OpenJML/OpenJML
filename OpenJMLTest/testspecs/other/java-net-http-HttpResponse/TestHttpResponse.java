import java.net.http.*;
import java.net.URI;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;

public class TestHttpResponse {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(new MyResponse());
        info(new MyResponse());
        apply(new MyResponse(), HttpResponse.BodyHandlers.ofString());
        push(HttpResponse.PushPromiseHandler.of(x -> HttpResponse.BodyHandlers.ofString(), new ConcurrentHashMap<>()), HttpRequest.newBuilder(URI.create("http://a.b/")).build());
        handlers();
        handlersFrom(new Text(), HttpResponse.BodySubscribers.discarding());
        handlersOther(HttpResponse.BodyHandlers.ofString(), Path.of("x"));
        handlersBad(HttpResponse.BodyHandlers.ofString(), Path.of("x"), new Text());
        subscribers();
        subscribersFrom(new Text(), HttpResponse.BodySubscribers.discarding());
        subscribersOther(HttpResponse.BodySubscribers.ofString(StandardCharsets.UTF_8), Path.of("x"));
        subscribersBad(HttpResponse.BodySubscribers.ofString(StandardCharsets.UTF_8), Path.of("x"), new Text());
        downloadBad(Path.of("."));
        System.out.println("DONE");
    }

    static class MyResponse implements HttpResponse<String>, HttpResponse.ResponseInfo {
        @org.jmlspecs.annotation.SkipEsc public int statusCode() { return 200; }
        @org.jmlspecs.annotation.SkipEsc public HttpRequest request() { return HttpRequest.newBuilder(uri()).build(); }
        @org.jmlspecs.annotation.SkipEsc public Optional<HttpResponse<String>> previousResponse() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public HttpHeaders headers() { return HttpHeaders.of(Map.of(), (x, y) -> true); }
        @org.jmlspecs.annotation.SkipEsc public String body() { return "a"; }
        @org.jmlspecs.annotation.SkipEsc public Optional<javax.net.ssl.SSLSession> sslSession() { return Optional.empty(); }
        @org.jmlspecs.annotation.SkipEsc public URI uri() { return URI.create("http://a.b/"); }
        @org.jmlspecs.annotation.SkipEsc public HttpClient.Version version() { return HttpClient.Version.HTTP_2; }
    }

    static class Text implements Flow.Subscriber<String> {
        @org.jmlspecs.annotation.SkipEsc public void onSubscribe(Flow.Subscription s) { }
        @org.jmlspecs.annotation.SkipEsc public void onNext(String s) { }
        @org.jmlspecs.annotation.SkipEsc public void onError(Throwable t) { }
        @org.jmlspecs.annotation.SkipEsc public void onComplete() { }
    }

    public static void query(HttpResponse<String> r) {
        int c = r.statusCode();
        int d = r.statusCode();
        HttpRequest q = r.request();
        Optional<HttpResponse<String>> p = r.previousResponse();
        HttpHeaders h = r.headers();
        /*@ nullable */ String b = r.body();
        /*@ nullable */ String b2 = r.body();
        Optional<javax.net.ssl.SSLSession> s = r.sslSession();
        URI u = r.uri();
        HttpClient.Version v = r.version();
        //@ check c == d & q != null & p != null & h != null & b == b2 & s != null & u != null & v != null;
    }

    public static void info(HttpResponse.ResponseInfo r) {
        int c = r.statusCode();
        int d = r.statusCode();
        HttpHeaders h = r.headers();
        HttpClient.Version v = r.version();
        //@ check c == d & h != null & v != null;
    }

    public static void apply(HttpResponse.ResponseInfo r, HttpResponse.BodyHandler<String> b) {
        try {
            HttpResponse.BodySubscriber<String> s = b.apply(r);
            CompletionStage<String> f = s.getBody();
            //@ check f != null;
        } catch (RuntimeException e) { }
    }

    public static void push(HttpResponse.PushPromiseHandler<String> p, HttpRequest r) {
        boolean t = false, u = false;
        try { p.applyPushPromise(r, r, h -> new CompletableFuture<>()); u = true; } catch (RuntimeException e) { t = true; }
        //@ check t | u;
    }

    public static void handlers() {
        HttpResponse.BodyHandler<Void> a = HttpResponse.BodyHandlers.discarding();
        HttpResponse.BodyHandler<String> b = HttpResponse.BodyHandlers.replacing("a");
        HttpResponse.BodyHandler<String> c = HttpResponse.BodyHandlers.ofString(StandardCharsets.UTF_8);
        HttpResponse.BodyHandler<java.io.InputStream> d = HttpResponse.BodyHandlers.ofInputStream();
        HttpResponse.BodyHandler<java.util.stream.Stream<String>> e = HttpResponse.BodyHandlers.ofLines();
        HttpResponse.BodyHandler<Void> g = HttpResponse.BodyHandlers.ofByteArrayConsumer(x -> { });
        HttpResponse.BodyHandler<byte[]> h = HttpResponse.BodyHandlers.ofByteArray();
        HttpResponse.BodyHandler<Flow.Publisher<List<ByteBuffer>>> i = HttpResponse.BodyHandlers.ofPublisher();
        //@ check a != null & b != null & c != null & d != null & e != null & g != null & h != null & i != null;
    }

    public static void handlersFrom(Text t, HttpResponse.BodySubscriber<Void> l) {
        HttpResponse.BodyHandler<Void> a = HttpResponse.BodyHandlers.fromLineSubscriber(t);
        HttpResponse.BodyHandler<String> b = HttpResponse.BodyHandlers.fromLineSubscriber(t, x -> "a", null);
        HttpResponse.BodyHandler<Void> c = HttpResponse.BodyHandlers.fromSubscriber(l);
        HttpResponse.BodyHandler<String> d = HttpResponse.BodyHandlers.fromSubscriber(l, x -> "a");
        //@ check a != null & b != null & c != null & d != null;
    }

    public static void handlersOther(HttpResponse.BodyHandler<String> t, Path f) {
        HttpResponse.BodyHandler<String> a = HttpResponse.BodyHandlers.buffering(t, 5);
        HttpResponse.BodyHandler<String> b = HttpResponse.BodyHandlers.ofString();
        try { HttpResponse.BodyHandlers.ofFile(f); HttpResponse.BodyHandlers.ofFile(f, StandardOpenOption.WRITE); } catch (IllegalArgumentException e) { }
        //@ check a != null & b != null;
    }

    public static void handlersBad(HttpResponse.BodyHandler<String> t, Path f, Text l) {
        boolean a = false, b = false, c = false;
        try { HttpResponse.BodyHandlers.buffering(t, 0); } catch (IllegalArgumentException e) { a = true; }
        try { HttpResponse.BodyHandlers.ofFile(f, StandardOpenOption.READ); } catch (IllegalArgumentException e) { b = true; }
        try { HttpResponse.BodyHandlers.fromLineSubscriber(l, x -> "a", ""); } catch (IllegalArgumentException e) { c = true; }
        //@ check a & b & c;
    }

    public static void subscribers() {
        HttpResponse.BodySubscriber<Void> a = HttpResponse.BodySubscribers.discarding();
        HttpResponse.BodySubscriber<String> b = HttpResponse.BodySubscribers.replacing("a");
        HttpResponse.BodySubscriber<String> c = HttpResponse.BodySubscribers.ofString(StandardCharsets.UTF_8);
        HttpResponse.BodySubscriber<java.io.InputStream> d = HttpResponse.BodySubscribers.ofInputStream();
        HttpResponse.BodySubscriber<java.util.stream.Stream<String>> e = HttpResponse.BodySubscribers.ofLines(StandardCharsets.UTF_8);
        HttpResponse.BodySubscriber<Void> g = HttpResponse.BodySubscribers.ofByteArrayConsumer(x -> { });
        HttpResponse.BodySubscriber<byte[]> h = HttpResponse.BodySubscribers.ofByteArray();
        HttpResponse.BodySubscriber<Flow.Publisher<List<ByteBuffer>>> i = HttpResponse.BodySubscribers.ofPublisher();
        //@ check a != null & b != null & c != null & d != null & e != null & g != null & h != null & i != null;
    }

    public static void subscribersFrom(Text t, HttpResponse.BodySubscriber<Void> l) {
        HttpResponse.BodySubscriber<Void> a = HttpResponse.BodySubscribers.fromLineSubscriber(t);
        HttpResponse.BodySubscriber<String> b = HttpResponse.BodySubscribers.fromLineSubscriber(t, x -> "a", StandardCharsets.UTF_8, null);
        HttpResponse.BodySubscriber<Void> c = HttpResponse.BodySubscribers.fromSubscriber(l);
        HttpResponse.BodySubscriber<String> d = HttpResponse.BodySubscribers.fromSubscriber(l, x -> "a");
        //@ check a != null & b != null & c != null & d != null;
    }

    public static void subscribersOther(HttpResponse.BodySubscriber<String> t, Path f) {
        HttpResponse.BodySubscriber<String> a = HttpResponse.BodySubscribers.buffering(t, 5);
        HttpResponse.BodySubscriber<Integer> b = HttpResponse.BodySubscribers.mapping(t, x -> 5);
        try { HttpResponse.BodySubscribers.ofFile(f); HttpResponse.BodySubscribers.ofFile(f, StandardOpenOption.WRITE); } catch (IllegalArgumentException e) { }
        //@ check a != null & b != null;
    }

    public static void subscribersBad(HttpResponse.BodySubscriber<String> t, Path f, Text l) {
        boolean a = false, b = false, c = false;
        try { HttpResponse.BodySubscribers.buffering(t, 0); } catch (IllegalArgumentException e) { a = true; }
        try { HttpResponse.BodySubscribers.ofFile(f, StandardOpenOption.READ); } catch (IllegalArgumentException e) { b = true; }
        try { HttpResponse.BodySubscribers.fromLineSubscriber(l, x -> "a", StandardCharsets.UTF_8, ""); } catch (IllegalArgumentException e) { c = true; }
        //@ check a & b & c;
    }

    public static void downloadBad(Path f) {
        boolean a = false;
        try { HttpResponse.BodyHandlers.ofFileDownload(f, StandardOpenOption.DELETE_ON_CLOSE); } catch (IllegalArgumentException e) { a = true; }
        //@ check a;
    }
}
