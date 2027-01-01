import java.util.concurrent.*;
import java.util.*;
import java.util.concurrent.TimeUnit;

public class TestLinkedTransferQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws InterruptedException {
        empty();
        offer("a", "b");
        order("b", "a");
        elementEmpty();
        removeEmpty();
        offerNull(null);
        contains("a", "b");
        removeAbsent("a", "b");
        removePresent("a");
        clear("a");
        fromCollection("a");
        fromNull(null);
        removeIfNull(null);
        removeIf("a");
        toArray("a");
        put("a");
        timed("a");
        pollTimeout();
        drain("a");
        drainSome("a", "b");
        drainSelf();
        drainNull(null);
        capacity("a");
        tryTransfer("a");
        System.out.println("DONE");
    }

    public static void empty() throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        boolean e = q.isEmpty();
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        /*@ nullable */ String r = q.poll();
        //@ check e && n == 0 && p == null && r == null;
    }

    public static void offer(String a, String b) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        boolean x = q.offer(a);
        //@ check x && q.size() == 1;
        /*@ nullable */ String p = q.peek();
        //@ check p == a;
        boolean y = q.offer(b);
        //@ check y && q.size() == 2;
    }

    public static void order(String a, String b) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        q.add(b);
        /*@ nullable */ String x = q.poll();
        //@ check x == a && q.size() == 1;
        /*@ nullable */ String y = q.peek();
        //@ check y == b;
    }

    public static void elementEmpty() throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        try {
            q.element();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void removeEmpty() throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        try {
            q.remove();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void offerNull(/*@ nullable */ String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        //@ assume a == null;
        try {
            q.offer(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void contains(String a, String b) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean x = q.contains(a);
        //@ check x;
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void removeAbsent(String a, String b) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.remove(b);
        //@ check !y && q.size() == 1;
    }

    public static void removePresent(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        boolean x = q.remove(a);
        //@ check x && q.isEmpty();
    }

    public static void clear(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        q.clear();
        boolean e = q.isEmpty();
        //@ check e;
    }

    public static void fromCollection(String a) throws InterruptedException {
        ArrayList<String> c = new ArrayList<>();
        c.add(a);
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>(c);
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        //@ check n == 1 && p == a;
    }

    public static void fromNull(/*@ nullable */ ArrayList<String> c) throws InterruptedException {
        //@ assume c == null;
        try {
            new LinkedTransferQueue<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIfNull(/*@ nullable */ java.util.function.Predicate<String> f) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        //@ assume f == null;
        try {
            q.removeIf(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIf(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        boolean b = q.removeIf(s -> s.length() == 1);
        //@ check b == q.isEmpty();
    }

    public static void toArray(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        Object[] x = q.toArray();
        //@ check x.length == 1;
    }

    public static void put(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.put(a);
        //@ check q.size() == 1;
        String x = q.take();
        //@ check x == a && q.isEmpty();
    }

    public static void timed(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        boolean b = q.offer(a, 1, TimeUnit.SECONDS);
        //@ check b && q.size() == 1;
        /*@ nullable */ String x = q.poll(1, TimeUnit.SECONDS);
        //@ check x == a && q.isEmpty();
    }

    public static void pollTimeout() throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        /*@ nullable */ String x = q.poll(1, TimeUnit.MILLISECONDS);
        //@ check x == null ==> q.isEmpty();
    }

    public static void drain(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        ArrayList<String> c = new ArrayList<>();
        int n = q.drainTo(c);
        //@ check n == 1 && q.isEmpty() && c.size() == 1;
        String x = c.get(0);
        //@ check x == a;
    }

    public static void drainSome(String a, String b) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        q.add(b);
        ArrayList<String> c = new ArrayList<>();
        int n = q.drainTo(c, 1);
        //@ check n == 1 && q.size() == 1 && c.size() == 1;
    }

    public static void drainSelf() throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        try {
            q.drainTo(q);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void drainNull(/*@ nullable */ ArrayList<String> c) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        //@ assume c == null;
        try {
            q.drainTo(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void capacity(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<String>();
        q.add(a);
        int m = q.remainingCapacity();
        //@ check m == Integer.MAX_VALUE;
    }

    public static void tryTransfer(String a) throws InterruptedException {
        LinkedTransferQueue<String> q = new LinkedTransferQueue<>();
        boolean b = q.tryTransfer(a);
        //@ check q.isEmpty();
        int n = q.getWaitingConsumerCount();
        //@ check n >= 0;
    }
}
