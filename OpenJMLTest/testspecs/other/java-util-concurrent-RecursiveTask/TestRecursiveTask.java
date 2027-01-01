import java.util.concurrent.*;

public class TestRecursiveTask {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        invoke();
        System.out.println("DONE");
    }

    static class Task extends RecursiveTask<Object> {
        //@ public normal_behavior
        //-RAC@   ensures !done;
        //@ pure
        public Task() { }

        protected Object compute() { return "t"; }
    }

    public static void invoke() {
        Task a = new Task();
        try {
            /*@ nullable */ Object v = a.invoke();
            /*@ nullable */ Object w = a.join();
            //@ check v == w;
        } catch (RuntimeException e) {
        }
    }
}
