import java.util.concurrent.*;

public class TestThreadPoolExecutor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(new LinkedBlockingQueue<Runnable>(), 1, 2, 5L);
        construct_more(new LinkedBlockingQueue<Runnable>(), Executors.defaultThreadFactory(), new ThreadPoolExecutor.DiscardPolicy());
        construct_bad(new LinkedBlockingQueue<Runnable>());
        settings(new LinkedBlockingQueue<Runnable>(), Executors.defaultThreadFactory(), new ThreadPoolExecutor.DiscardPolicy());
        setCorePoolSize(new LinkedBlockingQueue<Runnable>());
        settings_bad(new LinkedBlockingQueue<Runnable>());
        counts(new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, new LinkedBlockingQueue<Runnable>()));
        policies(new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, new LinkedBlockingQueue<Runnable>()), () -> {});
        System.out.println("DONE");
    }

    public static void construct(BlockingQueue<Runnable> q, int core, int max, long keep) {
        //@ assume 0 <= core <= max && 0 < max && 0 <= keep;
        ThreadPoolExecutor x = new ThreadPoolExecutor(core, max, keep, TimeUnit.SECONDS, q);
        int c = x.getCorePoolSize();
        int m = x.getMaximumPoolSize();
        Object w = x.getQueue();
        boolean a = x.allowsCoreThreadTimeOut();
        //@ check c == core && m == max && w == q && !a;
    }

    public static void construct_more(BlockingQueue<Runnable> q, ThreadFactory f, RejectedExecutionHandler h) {
        ThreadPoolExecutor x = new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, q, f, h);
        Object g = x.getThreadFactory();
        Object i = x.getRejectedExecutionHandler();
        //@ check g == f && i == h;
        ThreadPoolExecutor y = new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, q, f);
        Object g2 = y.getThreadFactory();
        //@ check g2 == f;
        ThreadPoolExecutor z = new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, q, h);
        Object i2 = z.getRejectedExecutionHandler();
        //@ check i2 == h;
    }

    public static void construct_bad(BlockingQueue<Runnable> q) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false, t5 = false;
        try { new ThreadPoolExecutor(-1, 1, 1L, TimeUnit.SECONDS, q); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { new ThreadPoolExecutor(0, 0, 1L, TimeUnit.SECONDS, q); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        try { new ThreadPoolExecutor(2, 1, 1L, TimeUnit.SECONDS, q); } catch (IllegalArgumentException e) { t3 = true; }
        //@ check t3;
        try { new ThreadPoolExecutor(1, 1, -1L, TimeUnit.SECONDS, q); } catch (IllegalArgumentException e) { t4 = true; }
        //@ check t4;
        try { new ThreadPoolExecutor(1, 1, 1L, TimeUnit.SECONDS, null); } catch (NullPointerException e) { t5 = true; }
        //@ check t5;
    }

    public static void settings(BlockingQueue<Runnable> q, ThreadFactory f, RejectedExecutionHandler h) {
        ThreadPoolExecutor x = new ThreadPoolExecutor(1, 4, 0L, TimeUnit.SECONDS, q);
        x.setThreadFactory(f);
        x.setRejectedExecutionHandler(h);
        Object g = x.getThreadFactory();
        Object i = x.getRejectedExecutionHandler();
        //@ check g == f && i == h;
        x.setMaximumPoolSize(3);
        int m = x.getMaximumPoolSize();
        //@ check m == 3;
        x.setKeepAliveTime(2L, TimeUnit.NANOSECONDS);
        long k = x.getKeepAliveTime(TimeUnit.NANOSECONDS);
        //@ check k == 2;
        x.allowCoreThreadTimeOut(true);
        boolean a = x.allowsCoreThreadTimeOut();
        //@ check a;
    }

    public static void setCorePoolSize(BlockingQueue<Runnable> q) {
        ThreadPoolExecutor x = new ThreadPoolExecutor(1, 4, 0L, TimeUnit.SECONDS, q);
        try {
            x.setCorePoolSize(2);
            int c = x.getCorePoolSize();
            //@ check c == 2;
        } catch (RuntimeException e) {
        }
    }

    public static void settings_bad(BlockingQueue<Runnable> q) {
        ThreadPoolExecutor x = new ThreadPoolExecutor(1, 4, 0L, TimeUnit.SECONDS, q);
        boolean t1 = false, t2 = false, t3 = false, t4 = false, t5 = false, t6 = false;
        try { x.setCorePoolSize(5); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { x.setMaximumPoolSize(0); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        try { x.setKeepAliveTime(-1L, TimeUnit.SECONDS); } catch (IllegalArgumentException e) { t3 = true; }
        //@ check t3;
        try { x.allowCoreThreadTimeOut(true); } catch (IllegalArgumentException e) { t4 = true; }
        //@ check t4;
        try { x.setThreadFactory(null); } catch (NullPointerException e) { t5 = true; }
        //@ check t5;
        try { x.setRejectedExecutionHandler(null); } catch (NullPointerException e) { t6 = true; }
        //@ check t6;
    }

    public static void counts(ThreadPoolExecutor x) {
        int a = x.getPoolSize();
        int b = x.getActiveCount();
        int c = x.getLargestPoolSize();
        long d = x.getTaskCount();
        long e = x.getCompletedTaskCount();
        //@ check a >= 0 && b >= 0 && c >= 0 && d >= 0 && e >= 0;
        Object s = x.toString();
        //@ check s != null;
    }

    public static void policies(ThreadPoolExecutor x, Runnable r) {
        new ThreadPoolExecutor.DiscardPolicy().rejectedExecution(r, x);
        boolean thrown = false;
        try { new ThreadPoolExecutor.AbortPolicy().rejectedExecution(r, x); } catch (RejectedExecutionException e) { thrown = true; }
        //@ check thrown;
        int k = 0;
        try {
            new ThreadPoolExecutor.CallerRunsPolicy().rejectedExecution(r, x);
            new ThreadPoolExecutor.DiscardOldestPolicy().rejectedExecution(r, x);
            k = 1;
        } catch (RuntimeException e) {
            k = 1;
        }
        //@ check k == 1;
        x.shutdown();
    }
}
