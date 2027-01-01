import java.util.concurrent.*;

public class TestFutureTask {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_null();
        cancel();
        run();
        System.out.println("DONE");
    }

    public static void construct_null() {
        boolean t1 = false, t2 = false;
        try { new FutureTask<Object>(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { new FutureTask<Object>(null, "r"); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void cancel() {
        FutureTask<Object> f = new FutureTask<Object>(() -> "r");
        boolean b = f.cancel(false);
        boolean d = f.isDone();
        boolean c = f.isCancelled();
        //@ check d && (b ==> c);
        boolean again = f.cancel(false);
        //@ check !again;
    }

    public static void run() {
        FutureTask<Object> f = new FutureTask<Object>(() -> {}, "r");
        int k = 0;
        try {
            f.run();
            k = 1;
        } catch (RuntimeException e) {
            k = 1;
        }
        //@ check k == 1;
        try {
            /*@ nullable */ Object v = f.get();
            /*@ nullable */ Object w = f.resultNow();
            //@ check v == w;
            f.get(1L, TimeUnit.SECONDS);
            boolean s = f.state() == Future.State.SUCCESS;
            //@ check s;
        } catch (InterruptedException | ExecutionException | CancellationException | TimeoutException e) {
        }
        Object str = f.toString();
        //@ check str != null;
    }
}
