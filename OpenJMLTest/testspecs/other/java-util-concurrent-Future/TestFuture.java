import java.util.concurrent.*;

public class TestFuture {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get(new FutureTask<Object>(() -> {}, "r") {{ run(); }});
        get_twice(new FutureTask<Object>(() -> {}, "r") {{ run(); }});
        get_time(new FutureTask<Object>(() -> {}, "r") {{ run(); }});
        resultNow(new FutureTask<Object>(() -> "r"));
        exceptionNow(new FutureTask<Object>(() -> {}, "r") {{ run(); }});
        System.out.println("DONE");
    }

    public static void get(Future<Object> f) {
        try {
            /*@ nullable */ Object v = f.get();
            boolean d = f.isDone();
            boolean c = f.isCancelled();
            //@ check d && !c;
            /*@ nullable */ Object w = f.resultNow();
            //@ check w == v;
            boolean s = f.state() == Future.State.SUCCESS;
            //@ check s;
        } catch (InterruptedException e) {
        } catch (ExecutionException e) {
            boolean s = f.state() == Future.State.FAILED;
            //@ check s;
        } catch (CancellationException e) {
            boolean c = f.isCancelled();
            //@ check c;
        }
    }

    public static void get_twice(Future<Object> f) {
        try {
            /*@ nullable */ Object v = f.get();
            /*@ nullable */ Object w = f.get();
            //@ check w == v;
            boolean b = f.cancel(true);
            //@ check !b;
        } catch (InterruptedException | ExecutionException | CancellationException e) {
        }
    }

    public static void get_time(Future<Object> f) {
        boolean done = false;
        try {
            f.get(1L, TimeUnit.SECONDS);
            done = f.isDone();
        } catch (InterruptedException | TimeoutException e) {
            done = true;
        } catch (ExecutionException | CancellationException e) {
            done = f.isDone();
        }
        //@ check done;
    }

    public static void resultNow(Future<Object> f) {
        int k = 0;
        try { f.resultNow(); k = 1; } catch (IllegalStateException e) { k = 1; }
        //@ check k == 1;
    }

    public static void exceptionNow(Future<Object> f) {
        try {
            f.get();
        } catch (ExecutionException e) {
            /*@ nullable */ Throwable t = f.exceptionNow();
        } catch (InterruptedException | CancellationException e) {
        }
        boolean thrown = false;
        try {
            f.get();
            try { f.exceptionNow(); } catch (IllegalStateException e) { thrown = true; }
            //@ check thrown;
        } catch (InterruptedException | ExecutionException | CancellationException e) {
        }
    }
}
