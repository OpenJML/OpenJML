import java.util.concurrent.*;

public class TestScheduledExecutorService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        schedule(Executors.newScheduledThreadPool(1));
        nulls(Executors.newScheduledThreadPool(1));
        periods(Executors.newScheduledThreadPool(1));
        System.out.println("DONE");
    }

    public static void schedule(ScheduledExecutorService x) {
        int k = 0;
        try {
            Object f = x.schedule(() -> "v", 1L, TimeUnit.NANOSECONDS);
            Object g = x.schedule(() -> {}, 1L, TimeUnit.NANOSECONDS);
            k = f != null && g != null ? 1 : 2;
        } catch (RejectedExecutionException e) {
            k = 1;
        }
        //@ check k == 1;
        x.shutdown();
    }

    public static void nulls(ScheduledExecutorService x) {
        boolean t1 = false, t2 = false, t3 = false;
        try { x.schedule((Runnable)null, 1L, TimeUnit.SECONDS); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { x.schedule((Callable<Object>)null, 1L, TimeUnit.SECONDS); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { x.schedule(() -> {}, 1L, null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        x.shutdown();
    }

    public static void periods(ScheduledExecutorService x) {
        boolean t1 = false, t2 = false;
        try { x.scheduleAtFixedRate(() -> {}, 1L, 0L, TimeUnit.SECONDS); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { x.scheduleWithFixedDelay(() -> {}, 1L, -1L, TimeUnit.SECONDS); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        x.shutdown();
    }
}
