import java.util.concurrent.*;
import java.util.concurrent.TimeUnit;

public class TestBlockingQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws InterruptedException {
        put(new LinkedBlockingQueue<String>(1), "a");
        offerTake(new ArrayBlockingQueue<String>(1), "a");
        System.out.println("DONE");
    }

    public static void put(BlockingQueue<String> q, String a) throws InterruptedException {
        //@ assume q.isEmpty();
        q.put(a);
    }

    public static void offerTake(ArrayBlockingQueue<String> r, String a) throws InterruptedException {
        //@ assume r.isEmpty();
        BlockingQueue<String> q = r;
        boolean b = q.offer(a);
        String x = q.take();
        //@ check b && x == a;
    }
}
