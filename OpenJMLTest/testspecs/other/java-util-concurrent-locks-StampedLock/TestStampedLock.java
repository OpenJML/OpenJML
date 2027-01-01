import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;

public class TestStampedLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        write();
        read();
        tryWrite();
        tryRead();
        timed();
        interruptibly();
        optimistic();
        convert();
        tryUnlock();
        stamps(0L);
        views();
        System.out.println("DONE");
    }

    public static void construct() {
        StampedLock k = new StampedLock();
        boolean w = k.isWriteLocked();
        boolean r = k.isReadLocked();
        int n = k.getReadLockCount();
        //@ check !w && !r && n == 0;
    }

    public static void write() {
        StampedLock k = new StampedLock();
        long s = k.writeLock();
        boolean w = k.isWriteLocked();
        boolean v = k.validate(s);
        //@ check w && v && StampedLock.isWriteLockStamp(s) && s != 0;
        k.unlockWrite(s);
        boolean w0 = k.isWriteLocked();
        boolean v0 = k.validate(s);
        //@ check !w0 && !v0;
    }

    public static void read() {
        StampedLock k = new StampedLock();
        long s = k.readLock();
        long t = k.readLock();
        int n = k.getReadLockCount();
        //@ check n == 2 && StampedLock.isReadLockStamp(s) && !StampedLock.isWriteLockStamp(s);
        k.unlockRead(t);
        k.unlock(s);
        int n0 = k.getReadLockCount();
        //@ check n0 == 0;
    }

    public static void tryWrite() {
        StampedLock k = new StampedLock();
        long s = k.tryWriteLock();
        boolean w = k.isWriteLocked();
        //@ check w == (s != 0);
        long t = k.tryWriteLock();
        //@ check s != 0 ==> t == 0;
        long u = k.tryReadLock();
        //@ check s != 0 ==> u == 0;
    }

    public static void tryRead() {
        StampedLock k = new StampedLock();
        long s = k.tryReadLock();
        int n = k.getReadLockCount();
        //@ check n == (s != 0 ? 1 : 0);
    }

    public static void timed() {
        StampedLock k = new StampedLock();
        try {
            long s = k.tryReadLock(1L, TimeUnit.SECONDS);
            int n = k.getReadLockCount();
            //@ check n == (s != 0 ? 1 : 0);
            if (s != 0) k.unlockRead(s);
            long t = k.tryWriteLock(1L, TimeUnit.SECONDS);
            boolean w = k.isWriteLocked();
            //@ check w == (t != 0);
        } catch (InterruptedException e) {
        }
    }

    public static void interruptibly() {
        StampedLock k = new StampedLock();
        try {
            long s = k.readLockInterruptibly();
            int n = k.getReadLockCount();
            //@ check n == 1;
            k.unlockRead(s);
            long t = k.writeLockInterruptibly();
            boolean w = k.isWriteLocked();
            //@ check w;
        } catch (InterruptedException e) {
        }
    }

    public static void optimistic() {
        StampedLock k = new StampedLock();
        long s = k.tryOptimisticRead();
        boolean v = k.validate(s);
        //@ check s != 0 && v && StampedLock.isOptimisticReadStamp(s);
        long w = k.writeLock();
        boolean v2 = k.validate(s);
        long z = k.tryOptimisticRead();
        //@ check !v2 && z == 0;
    }

    public static void convert() {
        StampedLock k = new StampedLock();
        long s = k.writeLock();
        long t = k.tryConvertToWriteLock(s);
        //@ check t == s;
        long r = k.tryConvertToReadLock(s);
        int n = k.getReadLockCount();
        //@ check r != 0 ==> n > 0;
        long o = k.tryConvertToOptimisticRead(r);
        //@ check o != 0 ==> StampedLock.isOptimisticReadStamp(o);
    }

    public static void tryUnlock() {
        StampedLock k = new StampedLock();
        boolean a = k.tryUnlockWrite();
        boolean b = k.tryUnlockRead();
        //@ check !a && !b;
        k.readLock();
        boolean c = k.tryUnlockRead();
        int n = k.getReadLockCount();
        //@ check c && n == 0;
        k.writeLock();
        boolean d = k.tryUnlockWrite();
        boolean w = k.isWriteLocked();
        //@ check d && !w;
    }

    public static void stamps(long s) {
        //@ check !(StampedLock.isWriteLockStamp(s) && StampedLock.isReadLockStamp(s));
        //@ check StampedLock.isLockStamp(s) ==> s != 0 && !StampedLock.isOptimisticReadStamp(s);
    }

    public static void views() {
        StampedLock k = new StampedLock();
        Object r = k.asReadLock();
        Object w = k.asWriteLock();
        Object rw = k.asReadWriteLock();
        Object s = k.toString();
        //@ check r != null && w != null && rw != null && s != null;
    }
}
