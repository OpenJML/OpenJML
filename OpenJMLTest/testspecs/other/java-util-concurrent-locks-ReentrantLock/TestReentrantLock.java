import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;

public class TestReentrantLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        construct_fair(true);
        lock_unlock();
        tryLock();
        tryLock_time();
        lockInterruptibly();
        newCondition();
        hasWaiters();
        queued(new Thread());
        hasQueuedThread_null();
        hasWaiters_null();
        sub();
        sub_waiting();
        System.out.println("DONE");
    }

    static class Sub extends ReentrantLock {
        //@ normal_behavior
        //-RAC@   ensures holdCount > 0 ==> \result != null;
        //@ pure
        /*@ nullable */ Thread owner() { return getOwner(); }
        //@ normal_behavior
        //-RAC@   ensures \fresh(\result);
        //@ pure
        java.util.Collection<Thread> queued() { return getQueuedThreads(); }
        //@ behavior
        //-RAC@   ensures \fresh(\result);
        //@   signals_only IllegalArgumentException, IllegalMonitorStateException;
        //@ pure
        java.util.Collection<Thread> waiting(Condition c) { return getWaitingThreads(c); }
    }

    public static void construct() {
        ReentrantLock k = new ReentrantLock();
        int n = k.getHoldCount();
        //@ check n == 0 && !k.isFair();
    }

    public static void construct_fair(boolean f) {
        ReentrantLock k = new ReentrantLock(f);
        int n = k.getHoldCount();
        //@ check n == 0 && k.isFair() == f;
    }

    public static void lock_unlock() {
        ReentrantLock k = new ReentrantLock();
        k.lock();
        int n1 = k.getHoldCount();
        boolean h = k.isHeldByCurrentThread();
        boolean b = k.isLocked();
        //@ check n1 == 1 && h && b;
        k.lock();
        int n2 = k.getHoldCount();
        //@ check n2 == 2;
        k.unlock();
        k.unlock();
        int n0 = k.getHoldCount();
        boolean h0 = k.isHeldByCurrentThread();
        //@ check n0 == 0 && !h0;
    }

    public static void tryLock() {
        ReentrantLock k = new ReentrantLock();
        if (k.tryLock()) {
            int n = k.getHoldCount();
            //@ check n == 1;
            boolean again = k.tryLock();
            int n2 = k.getHoldCount();
            //@ check again && n2 == 2;
        } else {
            int n = k.getHoldCount();
            //@ check n == 0;
        }
    }

    public static void tryLock_time() {
        ReentrantLock k = new ReentrantLock();
        try {
            boolean b = k.tryLock(1L, TimeUnit.SECONDS);
            int n = k.getHoldCount();
            //@ check n == (b ? 1 : 0);
        } catch (InterruptedException e) {
            int n = k.getHoldCount();
            //@ check n == 0;
        }
    }

    public static void lockInterruptibly() {
        ReentrantLock k = new ReentrantLock();
        try {
            k.lockInterruptibly();
            int n = k.getHoldCount();
            //@ check n == 1;
        } catch (InterruptedException e) {
            int n = k.getHoldCount();
            //@ check n == 0;
        }
    }

    public static void newCondition() {
        ReentrantLock k = new ReentrantLock();
        Condition c1 = k.newCondition();
        Condition c2 = k.newCondition();
        int n = k.getHoldCount();
        //@ check c1 != c2 && n == 0;
    }

    public static void hasWaiters() {
        ReentrantLock k = new ReentrantLock();
        Condition c = k.newCondition();
        k.lock();
        try {
            int w = k.getWaitQueueLength(c);
            //@ check w >= 0;
            boolean b = k.hasWaiters(c);
        } catch (IllegalArgumentException | IllegalMonitorStateException e) {
        }
    }

    public static void queued(Thread t) {
        ReentrantLock k = new ReentrantLock();
        int q = k.getQueueLength();
        boolean b1 = k.hasQueuedThreads();
        boolean b2 = k.hasQueuedThread(t);
        String s = k.toString();
        //@ check q >= 0 && s != null;
    }

    public static void hasQueuedThread_null() {
        ReentrantLock k = new ReentrantLock();
        boolean thrown = false;
        try { k.hasQueuedThread(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }

    public static void hasWaiters_null() {
        ReentrantLock k = new ReentrantLock();
        boolean t1 = false, t2 = false;
        try { k.hasWaiters(null); } catch (NullPointerException e) { t1 = true; }
        try { k.getWaitQueueLength(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t1 && t2;
    }

    public static void sub() {
        Sub k = new Sub();
        k.lock();
        /*@ nullable */ Object o = k.owner();
        //@ check o != null;
        Object q1 = k.queued();
        Object q2 = k.queued();
        //@ check q1 != q2;
    }

    public static void sub_waiting() {
        Sub k = new Sub();
        Condition c = k.newCondition();
        k.lock();
        try {
            Object q1 = k.waiting(c);
            //@ check q1 != k;
        } catch (IllegalArgumentException | IllegalMonitorStateException e) {
        }
    }
}
