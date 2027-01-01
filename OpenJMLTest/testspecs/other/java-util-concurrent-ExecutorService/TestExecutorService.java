import java.util.concurrent.*;

public class TestExecutorService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        shutdown(Executors.newSingleThreadExecutor());
        shutdownNow(Executors.newSingleThreadExecutor());
        close(Executors.newSingleThreadExecutor());
        awaitTermination(Executors.newSingleThreadExecutor());
        submit(Executors.newVirtualThreadPerTaskExecutor());
        nulls(Executors.newVirtualThreadPerTaskExecutor());
        invoke(Executors.newVirtualThreadPerTaskExecutor(), java.util.List.of(() -> "v"));
        invokeAny_null(Executors.newVirtualThreadPerTaskExecutor());
        System.out.println("DONE");
    }

    public static void shutdown(ExecutorService x) {
        //-RAC@ assume !x.isCommonPool;
        x.shutdown();
        boolean s = x.isShutdown();
        //@ check s;
    }

    public static void shutdownNow(ExecutorService x) {
        //-RAC@ assume !x.isCommonPool;
        Object l = x.shutdownNow();
        boolean s = x.isShutdown();
        //@ check s && l != null;
    }

    public static void close(ExecutorService x) {
        //-RAC@ assume !x.isCommonPool;
        x.close();
        boolean s = x.isShutdown();
        boolean t = x.isTerminated();
        //@ check s && t;
    }

    public static void awaitTermination(ExecutorService x) {
        //-RAC@ assume !x.isCommonPool;
        x.shutdown();
        try {
            boolean b = x.awaitTermination(1L, TimeUnit.SECONDS);
            boolean t = x.isTerminated();
            boolean s = x.isShutdown();
            //@ check s && (b ==> t);
        } catch (InterruptedException e) {
        }
    }

    public static void submit(ExecutorService x) {
        int k = 0;
        try {
            Object f = x.submit(() -> "v");
            Object g = x.submit(() -> {}, "w");
            k = f != null && g != null ? 1 : 2;
        } catch (RejectedExecutionException e) {
            k = 1;
        }
        //@ check k == 1;
        x.shutdown();
    }

    public static void nulls(ExecutorService x) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { x.submit((Callable<Object>)null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { x.submit((Runnable)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { x.submit(null, "r"); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { x.invokeAll(null); } catch (NullPointerException e) { t4 = true; } catch (InterruptedException e) { }
        //@ check t4;
        x.shutdown();
    }

    public static void invoke(ExecutorService x, java.util.Collection<Callable<Object>> c) {
        int k = 0;
        try { Object r = x.invokeAll(c); k = r != null ? 1 : 2; } catch (InterruptedException | RejectedExecutionException | NullPointerException e) { k = 1; }
        //@ check k == 1;
        try { Object r = x.invokeAll(c, 1L, TimeUnit.SECONDS); k = r != null ? 1 : 2; } catch (InterruptedException | RejectedExecutionException | NullPointerException e) { k = 1; }
        //@ check k == 1;
        x.shutdown();
    }

    public static void invokeAny_null(ExecutorService x) {
        boolean t1 = false, t2 = false;
        try { x.invokeAny(null); } catch (NullPointerException e) { t1 = true; } catch (InterruptedException | ExecutionException | IllegalArgumentException e) { }
        //@ check t1;
        try { x.invokeAny(null, 1L, TimeUnit.SECONDS); } catch (NullPointerException e) { t2 = true; } catch (InterruptedException | ExecutionException | TimeoutException | IllegalArgumentException e) { }
        //@ check t2;
        x.shutdown();
    }
}
