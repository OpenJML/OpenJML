import java.util.concurrent.*;

public class TestScheduledThreadPoolExecutor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(Executors.defaultThreadFactory(), new ThreadPoolExecutor.DiscardPolicy());
        construct_bad();
        policies();
        schedule_bad();
        System.out.println("DONE");
    }

    public static void construct(ThreadFactory f, RejectedExecutionHandler h) {
        ScheduledThreadPoolExecutor x = new ScheduledThreadPoolExecutor(3);
        int c = x.getCorePoolSize();
        int m = x.getMaximumPoolSize();
        //@ check c == 3 && m == Integer.MAX_VALUE;
        ScheduledThreadPoolExecutor y = new ScheduledThreadPoolExecutor(3, f, h);
        Object g = y.getThreadFactory();
        Object i = y.getRejectedExecutionHandler();
        //@ check g == f && i == h;
        ScheduledThreadPoolExecutor z = new ScheduledThreadPoolExecutor(3, f);
        ScheduledThreadPoolExecutor w = new ScheduledThreadPoolExecutor(3, h);
        Object g2 = z.getThreadFactory();
        Object i2 = w.getRejectedExecutionHandler();
        //@ check g2 == f && i2 == h;
    }

    public static void construct_bad() {
        boolean t1 = false, t2 = false;
        try { new ScheduledThreadPoolExecutor(-1); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { new ScheduledThreadPoolExecutor(1, (ThreadFactory)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void policies() {
        ScheduledThreadPoolExecutor x = new ScheduledThreadPoolExecutor(3);
        boolean a = x.getContinueExistingPeriodicTasksAfterShutdownPolicy();
        boolean b = x.getExecuteExistingDelayedTasksAfterShutdownPolicy();
        boolean c = x.getRemoveOnCancelPolicy();
        //@ check !a && b && !c;
        x.setRemoveOnCancelPolicy(true);
        x.setContinueExistingPeriodicTasksAfterShutdownPolicy(true);
        x.setExecuteExistingDelayedTasksAfterShutdownPolicy(false);
        boolean a2 = x.getContinueExistingPeriodicTasksAfterShutdownPolicy();
        boolean b2 = x.getExecuteExistingDelayedTasksAfterShutdownPolicy();
        boolean c2 = x.getRemoveOnCancelPolicy();
        int n = x.getCorePoolSize();
        //@ check a2 && !b2 && c2 && n == 3;
    }

    public static void schedule_bad() {
        ScheduledThreadPoolExecutor x = new ScheduledThreadPoolExecutor(1);
        boolean t1 = false, t2 = false;
        try { x.schedule((Runnable)null, 1L, TimeUnit.SECONDS); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { x.scheduleAtFixedRate(() -> {}, 1L, 0L, TimeUnit.SECONDS); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
    }
}
