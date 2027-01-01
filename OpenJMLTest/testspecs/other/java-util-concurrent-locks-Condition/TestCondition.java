import java.util.concurrent.locks.*;
import java.util.concurrent.TimeUnit;
import java.util.Date;

public class TestCondition {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        awaitNanos(new ReentrantLock().newCondition());
        signals(new ReentrantLock().newCondition());
        awaits(new ReentrantLock().newCondition());
        System.out.println("DONE");
    }

    public static void awaitNanos(Condition c) {
        long n = 0;
        try { n = c.awaitNanos(5L); } catch (InterruptedException | IllegalMonitorStateException e) { }
        //@ check n <= 5;
    }

    public static void signals(Condition c) {
        int k = 0;
        try { c.signal(); k = 1; } catch (IllegalMonitorStateException e) { k = 1; }
        //@ check k == 1;
        try { c.signalAll(); k = 2; } catch (IllegalMonitorStateException e) { k = 2; }
        //@ check k == 2;
    }

    public static void awaits(Condition c) {
        int k = 0;
        try { c.await(); k = 1; } catch (InterruptedException | IllegalMonitorStateException e) { k = 1; }
        //@ check k == 1;
        try { c.awaitUninterruptibly(); k = 2; } catch (IllegalMonitorStateException e) { k = 2; }
        //@ check k == 2;
        try { c.await(1L, TimeUnit.NANOSECONDS); k = 3; } catch (InterruptedException | IllegalMonitorStateException e) { k = 3; }
        //@ check k == 3;
        try { c.awaitUntil(new Date(0L)); k = 4; } catch (InterruptedException | IllegalMonitorStateException e) { k = 4; }
        //@ check k == 4;
    }
}
