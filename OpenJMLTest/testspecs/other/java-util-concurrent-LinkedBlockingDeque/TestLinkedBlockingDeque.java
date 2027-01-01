import java.util.concurrent.*;
import java.util.*;
import java.util.concurrent.TimeUnit;

public class TestLinkedBlockingDeque {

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
        fullOffer("a");
        fullAdd("a");
        badCapacity(0);
        ends("a", "b");
        stack("a", "b");
        occurrences("a");
        putEnds("a", "b");
        timedEnds("a", "b");
        fullEnds("a");
        System.out.println("DONE");
    }

    public static void empty() throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        boolean e = q.isEmpty();
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        /*@ nullable */ String r = q.poll();
        //@ check e && n == 0 && p == null && r == null;
    }

    public static void offer(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        boolean x = q.offer(a);
        //@ check x && q.size() == 1;
        /*@ nullable */ String p = q.peek();
        //@ check p == a;
        boolean y = q.offer(b);
        //@ check y && q.size() == 2;
    }

    public static void order(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        q.add(b);
        /*@ nullable */ String x = q.poll();
        //@ check x == a && q.size() == 1;
        /*@ nullable */ String y = q.peek();
        //@ check y == b;
    }

    public static void elementEmpty() throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        try {
            q.element();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void removeEmpty() throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        try {
            q.remove();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void offerNull(/*@ nullable */ String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        //@ assume a == null;
        try {
            q.offer(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void contains(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        //@ assume !a.equals(b);
        q.add(a);
        boolean x = q.contains(a);
        //@ check x;
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void removeAbsent(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.remove(b);
        //@ check !y && q.size() == 1;
    }

    public static void removePresent(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        boolean x = q.remove(a);
        //@ check x && q.isEmpty();
    }

    public static void clear(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        q.clear();
        boolean e = q.isEmpty();
        //@ check e;
    }

    public static void fromCollection(String a) throws InterruptedException {
        ArrayList<String> c = new ArrayList<>();
        c.add(a);
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(c);
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        //@ check n == 1 && p == a;
    }

    public static void fromNull(/*@ nullable */ ArrayList<String> c) throws InterruptedException {
        //@ assume c == null;
        try {
            new LinkedBlockingDeque<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIfNull(/*@ nullable */ java.util.function.Predicate<String> f) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        //@ assume f == null;
        try {
            q.removeIf(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIf(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        boolean b = q.removeIf(s -> s.length() == 1);
        //@ check b == q.isEmpty();
    }

    public static void toArray(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        Object[] x = q.toArray();
        //@ check x.length == 1;
    }

    public static void put(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.put(a);
        //@ check q.size() == 1;
        String x = q.take();
        //@ check x == a && q.isEmpty();
    }

    public static void timed(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        boolean b = q.offer(a, 1, TimeUnit.SECONDS);
        //@ check b && q.size() == 1;
        /*@ nullable */ String x = q.poll(1, TimeUnit.SECONDS);
        //@ check x == a && q.isEmpty();
    }

    public static void pollTimeout() throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        /*@ nullable */ String x = q.poll(1, TimeUnit.MILLISECONDS);
        //@ check x == null ==> q.isEmpty();
    }

    public static void drain(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        ArrayList<String> c = new ArrayList<>();
        int n = q.drainTo(c);
        //@ check n == 1 && q.isEmpty() && c.size() == 1;
        String x = c.get(0);
        //@ check x == a;
    }

    public static void drainSome(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.add(a);
        q.add(b);
        ArrayList<String> c = new ArrayList<>();
        int n = q.drainTo(c, 1);
        //@ check n == 1 && q.size() == 1 && c.size() == 1;
    }

    public static void drainSelf() throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        try {
            q.drainTo(q);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void drainNull(/*@ nullable */ ArrayList<String> c) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        //@ assume c == null;
        try {
            q.drainTo(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void capacity(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        int n = q.remainingCapacity();
        q.add(a);
        int m = q.remainingCapacity();
        //@ check n == 2 && m == 1;
    }

    public static void fullOffer(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(1);
        q.add(a);
        boolean b = q.offer(a);
        //@ check !b && q.size() == 1;
    }

    public static void fullAdd(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(1);
        q.add(a);
        BlockingQueue<String> r = q;
        try {
            r.add(a);
            //@ unreachable;
        } catch (IllegalStateException e) {
            //@ check q.size() == 1;
        }
    }

    public static void badCapacity(int n) throws InterruptedException {
        //@ assume n <= 0;
        try {
            new LinkedBlockingDeque<String>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void ends(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.addFirst(a);
        q.addFirst(b);
        String x = q.getFirst();
        String y = q.getLast();
        //@ check x == b && y == a;
        String z = q.removeLast();
        //@ check z == a && q.size() == 1;
    }

    public static void stack(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.push(a);
        q.push(b);
        String x = q.pop();
        /*@ nullable */ String y = q.pollFirst();
        /*@ nullable */ String z = q.pollLast();
        //@ check x == b && y == a && z == null;
    }

    public static void occurrences(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.offerFirst(a);
        q.offerLast(a);
        boolean x = q.removeFirstOccurrence(a);
        boolean y = q.removeLastOccurrence(a);
        boolean z = q.removeLastOccurrence(a);
        //@ check x && y && !z && q.isEmpty();
    }

    public static void putEnds(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        q.putFirst(a);
        q.putFirst(b);
        String x = q.takeLast();
        String y = q.takeFirst();
        //@ check x == a && y == b;
    }

    public static void timedEnds(String a, String b) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(2);
        boolean m = q.offerLast(a, 1, TimeUnit.SECONDS);
        boolean n = q.offerFirst(b, 1, TimeUnit.SECONDS);
        /*@ nullable */ String x = q.pollLast(1, TimeUnit.SECONDS);
        /*@ nullable */ String y = q.pollFirst(1, TimeUnit.SECONDS);
        //@ check m && n && x == a && y == b;
    }

    public static void fullEnds(String a) throws InterruptedException {
        LinkedBlockingDeque<String> q = new LinkedBlockingDeque<String>(1);
        q.addLast(a);
        boolean x = q.offerFirst(a);
        boolean y = q.offerLast(a);
        //@ check !x && !y && q.size() == 1;
    }
}
