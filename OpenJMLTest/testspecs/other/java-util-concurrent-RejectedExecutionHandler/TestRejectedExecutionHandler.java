import java.util.concurrent.*;

public class TestRejectedExecutionHandler {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        rejected(new ThreadPoolExecutor.DiscardPolicy(), () -> {}, new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, new LinkedBlockingQueue<Runnable>()));
        System.out.println("DONE");
    }

    public static void rejected(RejectedExecutionHandler h, Runnable r, ThreadPoolExecutor x) {
        int k = 0;
        try { h.rejectedExecution(r, x); k = 1; } catch (RuntimeException e) { k = 1; }
        //@ check k == 1;
    }
}
