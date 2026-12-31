import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;

public class TestAbstractQueuedLongSynchronizer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        state(5);
        cas();
        acquire();
        interruptibly();
        queries(new Thread());
        nulls();
        condition();
        System.out.println("DONE");
    }

    static class Simple extends AbstractQueuedLongSynchronizer {
        //@ normal_behavior
        //-RAC@   ensures state == 0;
        //@ pure
        Simple() { }

        //@ normal_behavior
        //-RAC@   ensures \result == state;
        //@ pure
        long get() { return getState(); }
        //@ normal_behavior
        //-RAC@   assignable state;
        //-RAC@   ensures state == n;
        void set(long n) { setState(n); }
        //@ normal_behavior
        //-RAC@   assignable state;
        //-RAC@   ensures \result ==> \old(state) == e && state == n;
        //-RAC@   ensures !\result ==> state == \old(state);
        boolean cas(long e, long n) { return compareAndSetState(e, n); }
        protected boolean tryAcquire(long arg) { return compareAndSetState(0, 1); }
        protected boolean tryRelease(long arg) { setState(0); return true; }
        protected long tryAcquireShared(long arg) { return 1; }
        protected boolean tryReleaseShared(long arg) { return true; }
        protected boolean isHeldExclusively() { return getState() == 1; }
    }

    public static void state(long n) {
        Simple s = new Simple();
        long a = s.get();
        //@ check a == 0;
        s.set(n);
        long b = s.get();
        //@ check b == n;
    }

    public static void cas() {
        Simple s = new Simple();
        boolean b = s.cas(0, 7);
        long a = s.get();
        //@ check a == (b ? 7 : 0);
        boolean c = s.cas(3, 4);
        //@ check !c;
    }

    public static void acquire() {
        Simple s = new Simple();
        int k = 0;
        s.acquire(1);
        k = 1;
        //@ check k == 1;
        s.release(1);
        s.acquireShared(1);
        s.releaseShared(1);
        k = 2;
        //@ check k == 2;
    }

    public static void interruptibly() {
        Simple s = new Simple();
        int k = 0;
        try {
            s.acquireInterruptibly(1);
            s.release(1);
            s.tryAcquireNanos(1, 1L);
            s.acquireSharedInterruptibly(1);
            s.tryAcquireSharedNanos(1, 1L);
            k = 1;
        } catch (InterruptedException e) {
            k = 1;
        }
        //@ check k == 1;
    }

    public static void queries(Thread t) {
        Simple s = new Simple();
        int n = s.getQueueLength();
        //@ check n >= 0;
        boolean b = s.hasQueuedThreads() | s.hasContended() | s.hasQueuedPredecessors() | s.isQueued(t);
        /*@ nullable */ Object f = s.getFirstQueuedThread();
        Object q = s.getQueuedThreads();
        Object x = s.getExclusiveQueuedThreads();
        Object h = s.getSharedQueuedThreads();
        //@ check q != x && x != h;
        Object str = s.toString();
        //@ check str != null;
    }

    public static void nulls() {
        Simple s = new Simple();
        boolean t1 = false, t2 = false;
        try { s.isQueued(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { s.owns(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void condition() {
        Simple s = new Simple();
        AbstractQueuedLongSynchronizer.ConditionObject c = s.new ConditionObject();
        boolean o = s.owns(c);
        int n = 0;
        try { n = s.getWaitQueueLength(c); } catch (RuntimeException e) { }
        //@ check n >= 0;
        try { s.hasWaiters(c); s.getWaitingThreads(c); c.signal(); c.signalAll(); } catch (RuntimeException e) { }
    }
}
