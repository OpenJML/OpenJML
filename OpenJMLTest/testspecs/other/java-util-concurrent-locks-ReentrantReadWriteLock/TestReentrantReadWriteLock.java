import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;

public class TestReentrantReadWriteLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(true);
        views();
        write();
        write_try();
        write_interruptibly();
        read();
        read_try();
        conditions();
        queries(new Thread());
        hasWaiters();
        nulls();
        sub();
        System.out.println("DONE");
    }

    static class Sub extends ReentrantReadWriteLock {
        //@ normal_behavior
        //-RAC@   ensures writerLock.holdCount > 0 ==> \result != null;
        //@ pure
        /*@ nullable */ Thread owner() { return getOwner(); }
        //@ normal_behavior
        //-RAC@   ensures \fresh(\result);
        //@ pure
        java.util.Collection<Thread> queued() { return getQueuedThreads(); }
        //@ normal_behavior
        //-RAC@   ensures \fresh(\result);
        //@ pure
        java.util.Collection<Thread> readers() { return getQueuedReaderThreads(); }
        //@ normal_behavior
        //-RAC@   ensures \fresh(\result);
        //@ pure
        java.util.Collection<Thread> writers() { return getQueuedWriterThreads(); }
        //@ behavior
        //-RAC@   ensures \fresh(\result);
        //@   signals_only IllegalArgumentException, IllegalMonitorStateException;
        //@ pure
        java.util.Collection<Thread> waiting(Condition c) { return getWaitingThreads(c); }
    }

    public static void construct(boolean f) {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock(f);
        //@ check rw.isFair() == f;
        ReentrantReadWriteLock d = new ReentrantReadWriteLock();
        int r = d.getReadHoldCount();
        int w = d.getWriteHoldCount();
        //@ check !d.isFair() && r == 0 && w == 0;
    }

    public static void views() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        //@ check rw.readLock() == rw.readLock() && rw.writeLock() == rw.writeLock();
    }

    public static void write() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        rw.writeLock().lock();
        int w = rw.getWriteHoldCount();
        int h = rw.writeLock().getHoldCount();
        boolean m = rw.isWriteLockedByCurrentThread() && rw.writeLock().isHeldByCurrentThread();
        boolean l = rw.isWriteLocked();
        //@ check w == 1 && h == 1 && m && l;
        rw.writeLock().unlock();
        int w0 = rw.getWriteHoldCount();
        //@ check w0 == 0;
    }

    public static void write_try() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        boolean b = rw.writeLock().tryLock();
        int w = rw.getWriteHoldCount();
        //@ check w == (b ? 1 : 0);
        try {
            boolean b2 = rw.writeLock().tryLock(1L, TimeUnit.SECONDS);
            int w2 = rw.getWriteHoldCount();
            //@ check b ==> b2 && w2 == 2;
        } catch (InterruptedException e) {
        }
    }

    public static void write_interruptibly() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        int w = -1;
        try { rw.writeLock().lockInterruptibly(); w = rw.getWriteHoldCount(); } catch (InterruptedException e) { w = 1; }
        //@ check w == 1;
    }

    public static void read() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        rw.readLock().lock();
        int h = rw.getReadHoldCount();
        int c = rw.getReadLockCount();
        //@ check h == 1 && c >= 1;
        rw.readLock().unlock();
        int h0 = rw.getReadHoldCount();
        //@ check h0 == 0;
    }

    public static void read_try() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        boolean b = rw.readLock().tryLock();
        int h = rw.getReadHoldCount();
        //@ check h == (b ? 1 : 0);
        try {
            boolean b2 = rw.readLock().tryLock(1L, TimeUnit.SECONDS);
            int h2 = rw.getReadHoldCount();
            //@ check h2 == h + (b2 ? 1 : 0);
            rw.readLock().lockInterruptibly();
            int h3 = rw.getReadHoldCount();
            //@ check h3 == h2 + 1;
        } catch (InterruptedException e) {
        }
    }

    public static void conditions() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        Condition c = rw.writeLock().newCondition();
        Condition d = rw.writeLock().newCondition();
        //@ check c != d;
        boolean thrown = false;
        try { rw.readLock().newCondition(); } catch (UnsupportedOperationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void queries(Thread t) {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        int q = rw.getQueueLength();
        //@ check q >= 0;
        boolean b = rw.hasQueuedThreads() | rw.hasQueuedThread(t);
        Object s = rw.toString();
        Object r = rw.readLock().toString();
        Object w = rw.writeLock().toString();
        //@ check s != null && r != null && w != null;
    }

    public static void hasWaiters() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        Condition c = rw.writeLock().newCondition();
        rw.writeLock().lock();
        try {
            int n = rw.getWaitQueueLength(c);
            //@ check n >= 0;
            boolean b = rw.hasWaiters(c);
        } catch (IllegalArgumentException | IllegalMonitorStateException e) {
        }
    }

    public static void nulls() {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        boolean t1 = false, t2 = false, t3 = false;
        try { rw.hasQueuedThread(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { rw.hasWaiters(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { rw.getWaitQueueLength(null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
    }

    public static void sub() {
        Sub rw = new Sub();
        Object q = rw.queued();
        Object r = rw.readers();
        Object w = rw.writers();
        //@ check q != r && r != w;
        rw.writeLock().lock();
        /*@ nullable */ Object o = rw.owner();
        //@ check o != null;
    }
}
