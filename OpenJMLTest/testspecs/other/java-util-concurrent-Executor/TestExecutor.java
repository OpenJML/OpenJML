import java.util.concurrent.*;

public class TestExecutor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        execute(r -> r.run());
        execute_null();
        System.out.println("DONE");
    }

    public static void execute(Executor x) {
        int k = 0;
        try { x.execute(() -> {}); k = 1; } catch (RuntimeException e) { k = 1; }
        //@ check k == 1;
    }

    public static void execute_null() {
        Executor x = Executors.newSingleThreadExecutor();
        boolean thrown = false;
        try { x.execute(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
        ((ExecutorService)x).shutdown();
    }
}
