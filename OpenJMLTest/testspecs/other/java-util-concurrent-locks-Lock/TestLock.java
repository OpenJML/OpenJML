import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;

public class TestLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        lock(new ReentrantLock());
        tryLock(new ReentrantLock());
        tryLock_time(new ReentrantLock());
        lockInterruptibly(new ReentrantLock());
        newCondition(new ReentrantLock());
        System.out.println("DONE");
    }

    public static void lock(Lock k) {
        //-RAC@ ghost int n = k.holdCount;
        k.lock();
        //-RAC@ check k.holdCount == n + 1;
        k.unlock();
        //-RAC@ check k.holdCount == n;
    }

    public static void tryLock(Lock k) {
        //-RAC@ ghost int n = k.holdCount;
        boolean b = k.tryLock();
        //-RAC@ check k.holdCount == (b ? n + 1 : n);
    }

    public static void tryLock_time(Lock k) {
        //-RAC@ ghost int n = k.holdCount;
        try {
            boolean b = k.tryLock(1L, TimeUnit.SECONDS);
            //-RAC@ check k.holdCount == (b ? n + 1 : n);
        } catch (InterruptedException e) {
            //-RAC@ check k.holdCount == n;
        }
    }

    public static void lockInterruptibly(Lock k) {
        //-RAC@ ghost int n = k.holdCount;
        try {
            k.lockInterruptibly();
            //-RAC@ check k.holdCount == n + 1;
        } catch (InterruptedException e) {
            //-RAC@ check k.holdCount == n;
        }
    }

    public static void newCondition(Lock k) {
        //-RAC@ ghost int n = k.holdCount;
        boolean ok = false;
        try {
            Condition c = k.newCondition();
            ok = c != null;
            //-RAC@ check k.holdCount == n;
        } catch (UnsupportedOperationException e) {
            ok = true;
        }
        //@ check ok;
    }
}
