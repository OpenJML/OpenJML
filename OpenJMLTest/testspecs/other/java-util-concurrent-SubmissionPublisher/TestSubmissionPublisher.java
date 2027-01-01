import java.util.concurrent.*;

public class TestSubmissionPublisher {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(r -> r.run());
        construct_bad();
        close();
        submit(new SubmissionPublisher<Object>());
        queries(new SubmissionPublisher<Object>());
        System.out.println("DONE");
    }

    public static void construct(Executor x) {
        SubmissionPublisher<Object> p = new SubmissionPublisher<>(x, 10);
        //@ check p.getExecutor() == x && p.getMaxBufferCapacity() >= 10;
        SubmissionPublisher<Object> q = new SubmissionPublisher<>(x, 10, null);
        SubmissionPublisher<Object> r = new SubmissionPublisher<>();
        //@ check q.getExecutor() == x && r.getMaxBufferCapacity() > 0;
    }

    public static void construct_bad() {
        boolean t1 = false, t2 = false;
        try { new SubmissionPublisher<Object>(null, 1); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { new SubmissionPublisher<Object>(r -> r.run(), 0); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
    }

    public static void close() {
        SubmissionPublisher<Object> p = new SubmissionPublisher<>();
        p.close();
        boolean c = p.isClosed();
        //@ check c;
        SubmissionPublisher<Object> q = new SubmissionPublisher<>();
        q.closeExceptionally(new RuntimeException());
        boolean d = q.isClosed();
        //@ check d;
    }

    public static void submit(SubmissionPublisher<Object> p) {
        int k = 0;
        try { k = p.submit("a"); } catch (RuntimeException e) { }
        //@ check k >= 0;
        boolean t1 = false, t2 = false, t3 = false;
        try { p.submit(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { p.offer(null, null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { p.subscribe(null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void queries(SubmissionPublisher<Object> p) {
        int n = p.getNumberOfSubscribers();
        int l = p.estimateMaximumLag();
        Object a = p.getSubscribers();
        Object b = p.getSubscribers();
        //@ check n >= 0 && l >= 0 && a != b;
    }
}
