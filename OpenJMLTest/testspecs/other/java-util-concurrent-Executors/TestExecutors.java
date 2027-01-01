import java.util.concurrent.*;

public class TestExecutors {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        pools(2);
        more_pools();
        scheduled();
        wrappers();
        bad_sizes();
        nulls();
        callables();
        privileged();
        System.out.println("DONE");
    }

    public static void pools(int n) {
        //@ assume 0 < n < 100;
        ExecutorService a = Executors.newFixedThreadPool(n);
        ExecutorService b = Executors.newFixedThreadPool(n, Executors.defaultThreadFactory());
        ExecutorService c = Executors.newWorkStealingPool(n);
        //@ check a != b && b != c;
        a.shutdown();
        b.shutdown();
        c.shutdown();
        boolean s = c.isShutdown();
        //@ check s;
    }

    public static void more_pools() {
        ThreadFactory f = Executors.defaultThreadFactory();
        ExecutorService a = Executors.newSingleThreadExecutor();
        ExecutorService b = Executors.newSingleThreadExecutor(f);
        //@ check a != b;
        a.shutdown();
        b.shutdown();
        ExecutorService c = Executors.newCachedThreadPool();
        ExecutorService d = Executors.newCachedThreadPool(f);
        //@ check c != d;
        c.shutdown();
        d.shutdown();
        ExecutorService e = Executors.newThreadPerTaskExecutor(f);
        ExecutorService g = Executors.newVirtualThreadPerTaskExecutor();
        ExecutorService h = Executors.newWorkStealingPool();
        //@ check e != g && g != h;
        e.shutdown();
        g.shutdown();
        h.shutdown();
    }

    public static void scheduled() {
        ThreadFactory f = Executors.defaultThreadFactory();
        ScheduledExecutorService a = Executors.newSingleThreadScheduledExecutor();
        ScheduledExecutorService b = Executors.newSingleThreadScheduledExecutor(f);
        ScheduledExecutorService c = Executors.newScheduledThreadPool(0);
        ScheduledExecutorService d = Executors.newScheduledThreadPool(1, f);
        //@ check a != b && c != d;
        a.shutdown();
        b.shutdown();
        c.shutdown();
        d.shutdown();
    }

    public static void wrappers() {
        ScheduledExecutorService x = Executors.newScheduledThreadPool(1);
        ExecutorService a = Executors.unconfigurableExecutorService(x);
        ScheduledExecutorService b = Executors.unconfigurableScheduledExecutorService(x);
        //@ check a != x && b != x;
        x.shutdown();
    }

    public static void bad_sizes() {
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { Executors.newFixedThreadPool(0); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { Executors.newWorkStealingPool(0); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        try { Executors.newScheduledThreadPool(-1); } catch (IllegalArgumentException e) { t3 = true; }
        //@ check t3;
        try { Executors.newWorkStealingPool(40000); } catch (IllegalArgumentException e) { t4 = true; }
        //@ check t4;
    }

    public static void nulls() {
        boolean t1 = false, t2 = false, t3 = false, t4 = false, t5 = false, t6 = false, t7 = false, t8 = false;
        try { Executors.newFixedThreadPool(1, null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { Executors.newSingleThreadExecutor(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { Executors.newCachedThreadPool(null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { Executors.newThreadPerTaskExecutor(null); } catch (NullPointerException e) { t4 = true; }
        //@ check t4;
        try { Executors.newSingleThreadScheduledExecutor(null); } catch (NullPointerException e) { t5 = true; }
        //@ check t5;
        try { Executors.newScheduledThreadPool(1, null); } catch (NullPointerException e) { t6 = true; }
        //@ check t6;
        try { Executors.unconfigurableExecutorService(null); } catch (NullPointerException e) { t7 = true; }
        //@ check t7;
        try { Executors.unconfigurableScheduledExecutorService(null); } catch (NullPointerException e) { t8 = true; }
        //@ check t8;
    }

    public static void callables() {
        Callable<Object> a = Executors.callable(() -> {}, "r");
        Callable<Object> b = Executors.callable(() -> {});
        //@ check a != b;
        boolean t1 = false, t2 = false, t3 = false;
        try { Executors.callable((Runnable)null, "r"); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { Executors.callable((Runnable)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { Executors.callable((java.security.PrivilegedAction<?>)null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void privileged() {
        boolean t1 = false, t2 = false;
        try { Executors.privilegedCallable(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { Executors.privilegedCallableUsingCurrentClassLoader(null); } catch (NullPointerException e) { t2 = true; } catch (SecurityException e) { }
        //@ check t2;
    }
}
