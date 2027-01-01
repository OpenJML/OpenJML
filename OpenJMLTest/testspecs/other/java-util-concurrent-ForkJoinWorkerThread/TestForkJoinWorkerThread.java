import java.util.concurrent.*;

public class TestForkJoinWorkerThread {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        System.out.println("DONE");
    }

    static class Worker extends ForkJoinWorkerThread {
        /*@ public behavior
          @   recommends p != null else NullPointerException;
          @*/
        //-RAC@   ensures pool == p;
        //@ pure
        public Worker(/*@ nullable */ ForkJoinPool p) { super(p); }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        worker();
    }

    public static void worker() {
        Worker w = new Worker(new ForkJoinPool(1));
        int i = w.getPoolIndex();
        int q = w.getQueuedTaskCount();
        //@ check i >= 0 && q >= 0;
    }
}
