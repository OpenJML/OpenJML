import java.util.concurrent.*;

public class TestFlow {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        defaultBufferSize();
        subscribe_null(new SubmissionPublisher<Object>());
        subscriber(new Sub(), new Ticket());
        System.out.println("DONE");
    }

    static class Ticket implements Flow.Subscription {
        public void request(long n) { }
        public void cancel() { }
    }
    static class Sub implements Flow.Subscriber<Object> {
        public void onSubscribe(Flow.Subscription s) { }
        public void onNext(Object o) { }
        public void onError(Throwable t) { }
        public void onComplete() { }
    }

    public static void defaultBufferSize() {
        int n = Flow.defaultBufferSize();
        //@ check n == 256;
    }

    public static void subscribe_null(Flow.Publisher<Object> p) {
        boolean thrown = false;
        try { p.subscribe(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }

    public static void subscriber(Flow.Subscriber<Object> s, Flow.Subscription c) {
        int k = 0;
        try {
            s.onSubscribe(c);
            s.onNext("a");
            s.onError(new RuntimeException());
            s.onComplete();
            c.request(1L);
            c.cancel();
            k = 1;
        } catch (RuntimeException e) {
            k = 1;
        }
        //@ check k == 1;
    }
}
