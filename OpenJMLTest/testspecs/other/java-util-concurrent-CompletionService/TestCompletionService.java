import java.util.concurrent.*;

public class TestCompletionService {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        submit(new ExecutorCompletionService<Object>(r -> r.run()));
        System.out.println("DONE");
    }

    public static void submit(CompletionService<Object> s) {
        int k = 0;
        try { s.submit(() -> "v"); k = 1; } catch (RejectedExecutionException e) { k = 1; }
        //@ check k == 1;
        boolean thrown = false;
        try { s.submit(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }
}
