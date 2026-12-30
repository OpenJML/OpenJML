import java.net.http.*;

public class TestWebSocketHandshakeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(null, new RuntimeException());
        System.out.println("DONE");
    }

    public static void construct(/*@ nullable */ HttpResponse<?> r, Throwable c) {
        WebSocketHandshakeException e = new WebSocketHandshakeException(r);
        /*@ nullable */ HttpResponse<?> s = e.getResponse();
        /*@ nullable */ Throwable d = e.getCause();
        WebSocketHandshakeException f = e.initCause(c);
        /*@ nullable */ Throwable g = e.getCause();
        //@ check s == r & d == null & f == e & g == c;
    }
}
