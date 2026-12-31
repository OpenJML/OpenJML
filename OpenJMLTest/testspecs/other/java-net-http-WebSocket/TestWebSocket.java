import java.net.http.*;
import java.nio.ByteBuffer;
import java.util.concurrent.*;

public class TestWebSocket {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        messages(new MySocket(), ByteBuffer.allocate(4));
        abort(new MySocket());
        badRequest(new MySocket(), 0);
        builder(HttpClient.newHttpClient().newWebSocketBuilder(), java.net.URI.create("ws://127.0.0.1:1/"), new MyListener());
        listen(new MyListener(), new MySocket());
        System.out.println("DONE");
    }

    static class MyListener implements WebSocket.Listener { }

    static class MySocket implements WebSocket {
        boolean closed;
        @org.jmlspecs.annotation.SkipEsc public CompletableFuture<WebSocket> sendText(CharSequence d, boolean l) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public CompletableFuture<WebSocket> sendBinary(ByteBuffer d, boolean l) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public CompletableFuture<WebSocket> sendPing(ByteBuffer m) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public CompletableFuture<WebSocket> sendPong(ByteBuffer m) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public CompletableFuture<WebSocket> sendClose(int c, String r) { return new CompletableFuture<>(); }
        @org.jmlspecs.annotation.SkipEsc public void request(long n) { if (n <= 0) throw new IllegalArgumentException(); }
        @org.jmlspecs.annotation.SkipEsc public String getSubprotocol() { return ""; }
        @org.jmlspecs.annotation.SkipEsc public boolean isOutputClosed() { return closed; }
        @org.jmlspecs.annotation.SkipEsc public boolean isInputClosed() { return closed; }
        @org.jmlspecs.annotation.SkipEsc public void abort() { closed = true; }
    }

    public static void messages(WebSocket w, ByteBuffer b) {
        CompletableFuture<WebSocket> f = w.sendText("a", true);
        CompletableFuture<WebSocket> g = w.sendBinary(b, true);
        CompletableFuture<WebSocket> h = w.sendPing(b);
        CompletableFuture<WebSocket> i = w.sendPong(b);
        CompletableFuture<WebSocket> j = w.sendClose(WebSocket.NORMAL_CLOSURE, "a");
        //@ check f != null & g != null & h != null & i != null & j != null;
    }

    public static void abort(WebSocket w) {
        w.request(5);
        String s = w.getSubprotocol();
        w.abort();
        boolean i = w.isInputClosed(), o = w.isOutputClosed();
        //@ check s != null & i & o;
    }

    public static void badRequest(WebSocket w, long n) {
        if (n > 0) return;
        boolean t = false;
        try { w.request(n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void builder(WebSocket.Builder b, java.net.URI u, WebSocket.Listener l) {
        WebSocket.Builder c = b.header("a", "b"), d = b.connectTimeout(java.time.Duration.ofSeconds(1)), e = b.subprotocols("c", "d");
        //@ check c == b & d == b & e == b;
        try {
            CompletableFuture<WebSocket> f = b.buildAsync(u, l);
            //@ check f != null;
        } catch (RuntimeException x) { }
    }

    public static void listen(WebSocket.Listener l, WebSocket w) {
        boolean t = false, u = false;
        try { l.onOpen(w); l.onText(w, "a", true); l.onBinary(w, ByteBuffer.allocate(4), true); l.onPing(w, ByteBuffer.allocate(4)); l.onPong(w, ByteBuffer.allocate(4)); l.onClose(w, 1000, "a"); l.onError(w, new RuntimeException()); u = true; } catch (RuntimeException e) { t = true; }
        //@ check t | u;
    }
}
