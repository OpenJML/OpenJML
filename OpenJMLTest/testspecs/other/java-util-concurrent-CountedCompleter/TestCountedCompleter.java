import java.util.concurrent.*;

public class TestCountedCompleter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(3);
        pending();
        complete();
        System.out.println("DONE");
    }

    static class Task extends CountedCompleter<Object> {
        //@ public normal_behavior
        //-RAC@   ensures !done && completer == c && pending == n;
        //@ pure
        public Task(/*@ nullable */ CountedCompleter<?> c, int n) { super(c, n); }

        //@ public normal_behavior
        //-RAC@   ensures !done && completer == c && pending == 0;
        //@ pure
        public Task(/*@ nullable */ CountedCompleter<?> c) { super(c); }

        //@ public normal_behavior
        //-RAC@   ensures !done && completer == null && pending == 0;
        //@ pure
        public Task() { }

        public void compute() { tryComplete(); }
    }

    public static void construct(int n) {
        Task r = new Task();
        Task a = new Task(r, n);
        Task b = new Task(a);
        //@ check r.getCompleter() == null && a.getCompleter() == r && b.getCompleter() == a;
        int p = a.getPendingCount();
        int q = r.getPendingCount();
        int s = b.getPendingCount();
        //@ check p == n && q == 0 && s == 0;
        Object o = r.getRoot();
        //@ check o == r;
    }

    public static void pending() {
        Task r = new Task();
        r.setPendingCount(5);
        r.addToPendingCount(2);
        int p = r.getPendingCount();
        //@ check p == 7;
        int d = r.decrementPendingCountUnlessZero();
        int q = r.getPendingCount();
        //@ check d == 7 && q == 6;
        boolean b = r.compareAndSetPendingCount(6, 0);
        boolean c = r.compareAndSetPendingCount(6, 1);
        int z = r.decrementPendingCountUnlessZero();
        int w = r.getPendingCount();
        //@ check b && !c && z == 0 && w == 0;
    }

    public static void complete() {
        Task r = new Task();
        int k = 0;
        try {
            r.complete("v");
            k = r.isDone() ? 1 : 2;
        } catch (RuntimeException e) {
            k = 1;
        }
        //@ check k == 1;
    }
}
