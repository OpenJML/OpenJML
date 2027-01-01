import java.util.concurrent.*;

public class TestExecutorCompletionService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        submit_take(new ExecutorCompletionService<Object>(r -> r.run()));
        nulls(new ExecutorCompletionService<Object>(r -> r.run(), new LinkedBlockingQueue<Future<Object>>()));
        System.out.println("DONE");
    }

    public static void submit_take(ExecutorCompletionService<Object> s) {
        try {
            s.submit(() -> "v");
            s.submit(() -> {}, "w");
            Future<Object> f = s.take();
            boolean d = f.isDone();
            //@ check d;
            /*@ nullable */ Future<Object> g = s.poll();
            boolean dg = g == null || g.isDone();
            //@ check dg;
            /*@ nullable */ Future<Object> h = s.poll(1L, TimeUnit.NANOSECONDS);
            boolean dh = h == null || h.isDone();
            //@ check dh;
        } catch (InterruptedException | RejectedExecutionException e) {
        }
    }

    public static void nulls(ExecutorCompletionService<Object> s) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { s.submit(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { s.submit(null, "r"); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { new ExecutorCompletionService<Object>(null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { new ExecutorCompletionService<Object>(r -> r.run(), null); } catch (NullPointerException e) { t4 = true; }
        //@ check t4;
    }
}
