import java.util.concurrent.*;
import java.util.*;

public class TestAbstractExecutorService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        submit(new Direct());
        submit_null(new Direct());
        invokeAll(new Direct(), List.of(() -> "v"));
        invokeAny_null(new Direct());
        System.out.println("DONE");
    }

    // Not verified: its state is constant
    static class Direct extends AbstractExecutorService {
        @org.jmlspecs.annotation.SkipEsc public void execute(/*@ nullable */ Runnable r) { if (r == null) throw new NullPointerException(); r.run(); }
        @org.jmlspecs.annotation.SkipEsc public void shutdown() { }
        @org.jmlspecs.annotation.SkipEsc public List<Runnable> shutdownNow() { return new ArrayList<Runnable>(); }
        @org.jmlspecs.annotation.SkipEsc public boolean isShutdown() { return true; }
        @org.jmlspecs.annotation.SkipEsc public boolean isTerminated() { return true; }
        @org.jmlspecs.annotation.SkipEsc public boolean awaitTermination(long t, TimeUnit u) { return true; }
    }

    public static void submit(AbstractExecutorService x) {
        int k = 0;
        try {
            Object f = x.submit(() -> "v");
            Object g = x.submit(() -> {}, "w");
            k = f != null && g != null ? 1 : 2;
        } catch (RejectedExecutionException e) {
            k = 1;
        }
        //@ check k == 1;
    }

    public static void submit_null(AbstractExecutorService x) {
        boolean t1 = false, t2 = false, t3 = false;
        try { x.submit((Callable<Object>)null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { x.submit((Runnable)null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { x.submit(null, "r"); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void invokeAll(AbstractExecutorService x, Collection<Callable<Object>> c) {
        int k = 0;
        try { Object r = x.invokeAll(c); k = r != null ? 1 : 2; } catch (InterruptedException | RejectedExecutionException | NullPointerException e) { k = 1; }
        //@ check k == 1;
    }

    public static void invokeAny_null(AbstractExecutorService x) {
        boolean t1 = false, t2 = false;
        try { x.invokeAny(null); } catch (NullPointerException e) { t1 = true; } catch (InterruptedException | ExecutionException | IllegalArgumentException e) { }
        //@ check t1;
        try { x.invokeAny(null, 1L, TimeUnit.SECONDS); } catch (NullPointerException e) { t2 = true; } catch (InterruptedException | ExecutionException | TimeoutException | IllegalArgumentException e) { }
        //@ check t2;
    }
}
