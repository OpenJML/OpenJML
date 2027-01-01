import java.util.concurrent.CountDownLatch;

// Tests CountDownLatch (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestCountDownLatch {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        count();
        awaitZero();
        wrong_count();
        wrong_await();
        negative();
        countToZero();
        timedAwait();
        string();
        wrong_timedAwait();
        wrong_timedAwaitInterrupted();
        countStaysZero();
        wrong_awaitCount();
        System.out.println("DONE");
    }

    public static void count() {
        CountDownLatch c = new CountDownLatch(2);
        c.countDown();
        long n = c.getCount();
        //@ check n == 1;
    }

    public static void awaitZero() throws InterruptedException {
        CountDownLatch c = new CountDownLatch(0);
        c.await();
        long n = c.getCount();
        //@ check n == 0;
    }

    public static void wrong_count() {
        CountDownLatch c = new CountDownLatch(2);
        long n = c.getCount();
        //@ check n == 1;
    }

    public static void wrong_await() {
        CountDownLatch c = new CountDownLatch(1);
        Thread.currentThread().interrupt();
        boolean threw = false;
        try {
            c.await();
        } catch (InterruptedException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void negative() {
        boolean threw = false;
        try {
            new CountDownLatch(-1);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void countToZero() throws InterruptedException {
        CountDownLatch c = new CountDownLatch(2);
        c.countDown();
        c.countDown();
        c.countDown();
        long n = c.getCount();
        //@ check n == 0;
        c.await();
    }

    public static void timedAwait() throws InterruptedException {
        CountDownLatch c = new CountDownLatch(2);
        c.countDown();
        c.countDown();
        boolean b = c.await(1L, java.util.concurrent.TimeUnit.SECONDS);
        if (b) {
            long n = c.getCount();
            //@ check n == 0;
        }
    }

    public static void string() {
        CountDownLatch c = new CountDownLatch(1);
        String s = c.toString();
        //@ check s != null;
    }

    public static void wrong_timedAwait() throws InterruptedException {
        CountDownLatch c = new CountDownLatch(2);
        boolean b = c.await(1L, java.util.concurrent.TimeUnit.MILLISECONDS);
        //@ check b;
    }

    public static void wrong_timedAwaitInterrupted() {
        CountDownLatch c = new CountDownLatch(2);
        Thread.currentThread().interrupt();
        boolean threw = false;
        try {
            c.await(1L, java.util.concurrent.TimeUnit.MILLISECONDS);
        } catch (InterruptedException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void countStaysZero() throws Exception {
        CountDownLatch c = new CountDownLatch(0);
        c.countDown();
        long n = c.getCount();
        //@ check n == 0;
    }

    public static void wrong_awaitCount() throws Exception {
        CountDownLatch c = new CountDownLatch(1);
        c.countDown();
        c.await();
        long n = c.getCount();
        //@ check n == 1;
    }
}
