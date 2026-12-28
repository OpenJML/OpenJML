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
}
