import java.util.concurrent.*;
import java.util.*;

public class TestForkJoinPool {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(2);
        construct_bad();
        commonPool();
        invoke(ForkJoinPool.commonPool(), ForkJoinTask.adapt(() -> "c"));
        nulls(ForkJoinPool.commonPool());
        setParallelism();
        counts(ForkJoinPool.commonPool());
        System.out.println("DONE");
    }

    public static void construct(int n) {
        //@ assume 0 < n < 100;
        ForkJoinPool p = new ForkJoinPool(n);
        int k = p.getParallelism();
        //@ check k == n;
        p.shutdown();
        boolean s = p.isShutdown();
        //@ check s;
        ForkJoinPool q = new ForkJoinPool(n, ForkJoinPool.defaultForkJoinWorkerThreadFactory, null, true);
        int k2 = q.getParallelism();
        //@ check k2 == n;
        q.close();
        boolean t = q.isTerminated();
        //@ check t;
    }

    public static void construct_bad() {
        boolean t1 = false, t2 = false, t3 = false;
        try { new ForkJoinPool(0); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { new ForkJoinPool(40000); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        try { new ForkJoinPool(1, null, null, true); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void commonPool() {
        ForkJoinPool p = ForkJoinPool.commonPool();
        int k = p.getParallelism();
        int c = ForkJoinPool.getCommonPoolParallelism();
        //@ check k > 0 && c >= 0;
    }

    public static void invoke(ForkJoinPool p, ForkJoinTask<Object> t) {
        try {
            /*@ nullable */ Object v = p.invoke(t);
            /*@ nullable */ Object w = t.resultNow();
            //@ check v == w;
            Object s = p.submit(t);
            //@ check s == t;
        } catch (RuntimeException e) {
        }
    }

    public static void nulls(ForkJoinPool p) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { p.invoke(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { p.execute((Runnable)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { p.submit((Callable<Object>)null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { p.execute((ForkJoinTask<?>)null); } catch (NullPointerException e) { t4 = true; }
        //@ check t4;
    }

    public static void setParallelism() {
        ForkJoinPool p = new ForkJoinPool(2);
        try {
            int old = p.setParallelism(3);
            int n = p.getParallelism();
            //@ check old == 2 && n == 3;
        } catch (UnsupportedOperationException | SecurityException e) {
        }
        boolean thrown = false;
        try { p.setParallelism(0); } catch (IllegalArgumentException e) { thrown = true; } catch (UnsupportedOperationException | SecurityException e) { }
        //@ check thrown;
    }

    public static void counts(ForkJoinPool p) {
        int a = p.getPoolSize();
        int b = p.getRunningThreadCount();
        int c = p.getActiveThreadCount();
        long d = p.getStealCount();
        long e = p.getQueuedTaskCount();
        int f = p.getQueuedSubmissionCount();
        //@ check a >= 0 && b >= 0 && c >= 0 && d >= 0 && e >= 0 && f >= 0;
        Object s = p.toString();
        //@ check s != null;
    }
}
