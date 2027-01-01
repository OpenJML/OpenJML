import java.util.concurrent.*;
import java.util.*;
import java.util.concurrent.TimeUnit;

public class TestDelayQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws InterruptedException {
        offer(new Item());
        put(new Item());
        capacity();
        System.out.println("DONE");
    }

    static class Item implements Delayed {
        //@ public normal_behavior
        //@   ensures true;
        //@ pure
        public Item() { }

        public long getDelay(TimeUnit unit) { return 0; }

        public int compareTo(Delayed o) { return 0; }
    }

    public static void offer(Item a) throws InterruptedException {
        DelayQueue<Item> q = new DelayQueue<>();
        boolean b = q.offer(a);
        int n = q.size();
        /*@ nullable */ Item p = q.peek();
        //@ check b && n == 1 && p == a;
    }

    public static void put(Item a) throws InterruptedException {
        DelayQueue<Item> q = new DelayQueue<>();
        q.put(a);
        Item x = q.take();
        //@ check x == a && q.isEmpty();
    }

    public static void capacity() throws InterruptedException {
        DelayQueue<Item> q = new DelayQueue<>();
        int n = q.remainingCapacity();
        //@ check n == Integer.MAX_VALUE;
    }
}
