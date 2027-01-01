import java.util.concurrent.*;
import java.util.*;

public class TestSynchronousQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        offerNull(null);
        System.out.println("DONE");
    }

    public static void empty() {
        SynchronousQueue<String> q = new SynchronousQueue<>();
        SynchronousQueue<String> f = new SynchronousQueue<>(true);
        int n = q.size();
        /*@ nullable */ String p = f.peek();
        int c = q.remainingCapacity();
        //@ check n == 0 && p == null && c == 0;
    }

    public static void offerNull(/*@ nullable */ String a) {
        //@ assume a == null;
        SynchronousQueue<String> q = new SynchronousQueue<>();
        try {
            q.offer(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
