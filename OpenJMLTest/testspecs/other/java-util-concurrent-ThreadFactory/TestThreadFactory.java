import java.util.concurrent.*;

public class TestThreadFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        newThread(Executors.defaultThreadFactory(), () -> {});
        System.out.println("DONE");
    }

    public static void newThread(ThreadFactory f, Runnable r) {
        int k = 0;
        try { /*@ nullable */ Thread t = f.newThread(r); k = 1; } catch (RuntimeException e) { k = 1; }
        //@ check k == 1;
    }
}
