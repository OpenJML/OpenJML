import java.util.concurrent.*;

public class TestCyclicBarrier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(3);
        construct_bad();
        await();
        System.out.println("DONE");
    }

    public static void construct(int n) {
        //@ assume n > 0;
        CyclicBarrier b = new CyclicBarrier(n);
        CyclicBarrier c = new CyclicBarrier(n, () -> {});
        CyclicBarrier d = new CyclicBarrier(n, null);
        //@ check b.getParties() == n && c.getParties() == n && d.getParties() == n;
        int w = b.getNumberWaiting();
        //@ check 0 <= w <= n;
        boolean broken = b.isBroken();
        b.reset();
        //@ check b.getParties() == n;
    }

    public static void construct_bad() {
        boolean t1 = false, t2 = false;
        try { new CyclicBarrier(0); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { new CyclicBarrier(-1, null); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
    }

    public static void await() {
        CyclicBarrier b = new CyclicBarrier(1);
        int k = 0;
        try { k = b.await(); } catch (InterruptedException | BrokenBarrierException | RuntimeException e) { }
        //@ check k == 0;
        try { k = b.await(1L, TimeUnit.SECONDS); } catch (InterruptedException | BrokenBarrierException | TimeoutException | RuntimeException e) { }
        //@ check k == 0;
    }
}
