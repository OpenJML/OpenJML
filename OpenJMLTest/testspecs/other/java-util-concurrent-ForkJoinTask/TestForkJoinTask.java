import java.util.concurrent.*;
import java.util.*;

public class TestForkJoinTask {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        adapt();
        join(ForkJoinTask.adapt(() -> "c"));
        quietly(ForkJoinTask.adapt(() -> "c"));
        cancel(ForkJoinTask.adapt(() -> "c"));
        completeExceptionally(ForkJoinTask.adapt(() -> "c"));
        invokeAll(ForkJoinTask.adapt(() -> "c"), ForkJoinTask.adapt(() -> "d"));
        invokeAll_null(ForkJoinTask.adapt(() -> "c"));
        tags();
        queues();
        System.out.println("DONE");
    }

    public static void adapt() {
        ForkJoinTask<Object> t = ForkJoinTask.adapt(() -> {}, "r");
        ForkJoinTask<Object> c = ForkJoinTask.adapt(() -> "c");
        ForkJoinTask<Object> i = ForkJoinTask.adaptInterruptible(() -> "c");
        Object r = ForkJoinTask.adapt(() -> {});
        //@ check t != c && c != i && i != r;
        boolean t1 = false, t2 = false, t3 = false;
        try { ForkJoinTask.adapt((Runnable)null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { ForkJoinTask.adapt((Callable<Object>)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { ForkJoinTask.adapt(null, "r"); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void join(ForkJoinTask<Object> t) {
        try {
            Object f = t.fork();
            //@ check f == t;
            /*@ nullable */ Object v = t.join();
            boolean d = t.isDone();
            boolean n = t.isCompletedNormally();
            boolean a = t.isCompletedAbnormally();
            //@ check d && n && !a;
            /*@ nullable */ Object w = t.invoke();
            /*@ nullable */ Object r = t.resultNow();
            //@ check v == w && r == v;
            /*@ nullable */ Object x = t.getException();
            //@ check x == null;
        } catch (RuntimeException e) {
        }
    }

    public static void quietly(ForkJoinTask<Object> t) {
        t.quietlyInvoke();
        boolean d = t.isDone();
        //@ check d;
        t.quietlyJoin();
        boolean d2 = t.isDone();
        //@ check d2;
        t.reinitialize();
        t.quietlyComplete();
        boolean d3 = t.isDone();
        //@ check d3;
    }

    public static void cancel(ForkJoinTask<Object> t) {
        boolean b = t.cancel(true);
        if (b) {
            boolean c = t.isCancelled();
            boolean a = t.isCompletedAbnormally();
            /*@ nullable */ Object x = t.getException();
            //@ check c && a && x != null;
        }
    }

    public static void completeExceptionally(ForkJoinTask<Object> t) {
        t.completeExceptionally(new RuntimeException());
        boolean d = t.isDone();
        //@ check d;
    }

    public static void invokeAll(ForkJoinTask<Object> t, ForkJoinTask<Object> u) {
        try {
            ForkJoinTask.invokeAll(t, u);
            boolean b = t.isDone() && u.isDone();
            //@ check b;
        } catch (RuntimeException e) {
        }
    }

    public static void invokeAll_null(ForkJoinTask<Object> t) {
        boolean t1 = false, t2 = false, t3 = false;
        try { ForkJoinTask.invokeAll(t, null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { ForkJoinTask.invokeAll((ForkJoinTask<?>[])null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { ForkJoinTask.invokeAll((Collection<ForkJoinTask<Object>>)null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void tags() {
        ForkJoinTask<Object> t = ForkJoinTask.adapt(() -> "c");
        short old = t.setForkJoinTaskTag((short)5);
        short g = t.getForkJoinTaskTag();
        //@ check g == 5;
        boolean b = t.compareAndSetForkJoinTaskTag((short)5, (short)6);
        boolean c = t.compareAndSetForkJoinTaskTag((short)5, (short)7);
        short h = t.getForkJoinTaskTag();
        //@ check b && !c && h == 6;
    }

    public static void queues() {
        int n = ForkJoinTask.getQueuedTaskCount();
        //@ check n >= 0;
        /*@ nullable */ Object p = ForkJoinTask.getPool();
        boolean in = ForkJoinTask.inForkJoinPool();
        //@ check p != null ==> in;
    }
}
