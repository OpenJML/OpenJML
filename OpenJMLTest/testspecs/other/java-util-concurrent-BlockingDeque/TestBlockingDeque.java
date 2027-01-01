import java.util.concurrent.*;

public class TestBlockingDeque {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws InterruptedException {
        ends(new LinkedBlockingDeque<String>(1), "a");
        System.out.println("DONE");
    }

    public static void ends(LinkedBlockingDeque<String> r, String a) throws InterruptedException {
        //@ assume r.isEmpty();
        BlockingDeque<String> q = r;
        q.putLast(a);
        String x = q.takeFirst();
        //@ check x == a;
    }
}
