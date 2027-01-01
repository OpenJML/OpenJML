import java.util.concurrent.*;

public class TestSemaphore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(3, true);
        tryAcquire();
        tryAcquire_n(2);
        acquire();
        tryAcquire_time();
        drain(4);
        negative();
        queries();
        sub();
        System.out.println("DONE");
    }

    static class Sub extends Semaphore {
        //@ normal_behavior
        //-RAC@   ensures permits == n;
        //@ pure
        Sub(int n) { super(n); }

        //@ normal_behavior
        //@   requires n >= 0;
        //-RAC@   requires permits >= Integer.MIN_VALUE + n;
        //-RAC@   assignable objectState;
        //-RAC@   ensures permits == \old(permits) - n;
        public void reduce(int n) { reducePermits(n); }

        //@ normal_behavior
        //-RAC@   ensures \fresh(\result);
        //@ pure
        public Object queued() { return getQueuedThreads(); }
    }

    public static void construct(int n, boolean f) {
        Semaphore s = new Semaphore(n, f);
        int a = s.availablePermits();
        //@ check a == n && s.isFair() == f;
        Semaphore t = new Semaphore(n);
        int b = t.availablePermits();
        //@ check b == n && !t.isFair();
    }

    public static void tryAcquire() {
        Semaphore s = new Semaphore(1);
        boolean b = s.tryAcquire();
        boolean c = s.tryAcquire();
        int a = s.availablePermits();
        //@ check b && !c && a == 0;
        s.release();
        int d = s.availablePermits();
        //@ check d == 1;
    }

    public static void tryAcquire_n(int n) {
        //@ assume 0 <= n <= 5;
        Semaphore s = new Semaphore(5);
        boolean b = s.tryAcquire(n);
        int a = s.availablePermits();
        //@ check b && a == 5 - n;
        boolean c = s.tryAcquire(6);
        //@ check !c;
        s.release(n);
        int d = s.availablePermits();
        //@ check d == 5;
    }

    public static void acquire() {
        Semaphore s = new Semaphore(5);
        s.acquireUninterruptibly();
        s.acquireUninterruptibly(2);
        int a = s.availablePermits();
        //@ check a == 2;
        try {
            s.acquire();
            int b = s.availablePermits();
            //@ check b == 1;
            s.acquire(1);
            int c = s.availablePermits();
            //@ check c == 0;
        } catch (InterruptedException e) {
        }
    }

    public static void tryAcquire_time() {
        Semaphore s = new Semaphore(3);
        try {
            boolean b = s.tryAcquire(1L, TimeUnit.SECONDS);
            boolean c = s.tryAcquire(2, 1L, TimeUnit.SECONDS);
            int a = s.availablePermits();
            //@ check b && c && a == 0;
        } catch (InterruptedException e) {
        }
    }

    public static void drain(int n) {
        Semaphore s = new Semaphore(n);
        int d = s.drainPermits();
        int a = s.availablePermits();
        //@ check d == n && a == 0;
    }

    public static void negative() {
        Semaphore s = new Semaphore(3);
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { s.tryAcquire(-1); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { s.release(-1); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
        try { s.acquireUninterruptibly(-1); } catch (IllegalArgumentException e) { t3 = true; }
        //@ check t3;
        try { s.acquire(-1); } catch (IllegalArgumentException e) { t4 = true; } catch (InterruptedException e) { }
        //@ check t4;
    }

    public static void queries() {
        Semaphore s = new Semaphore(3);
        int q = s.getQueueLength();
        boolean b = s.hasQueuedThreads();
        Object str = s.toString();
        //@ check q >= 0 && str != null;
    }

    public static void sub() {
        Sub s = new Sub(3);
        s.reduce(5);
        int a = s.availablePermits();
        //@ check a == -2;
        Object q = s.queued();
        Object r = s.queued();
        //@ check q != r;
    }
}
