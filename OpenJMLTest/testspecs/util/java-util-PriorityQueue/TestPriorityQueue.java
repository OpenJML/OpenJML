import java.util.*;

public class TestPriorityQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        offer("a", "b");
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
        comparator(Comparator.reverseOrder());
        badCapacity(0);
        copy(new PriorityQueue<String>(List.of("a", "b")));
        System.out.println("DONE");
    }

    public static void empty() {
        PriorityQueue<String> q = new PriorityQueue<String>();
        boolean e = q.isEmpty();
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        /*@ nullable */ String r = q.poll();
        //@ check e && n == 0 && p == null && r == null;
    }

    public static void offer(String a, String b) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        boolean x = q.offer(a);
        //@ check x && q.size() == 1;
        /*@ nullable */ String p = q.peek();
        //@ check p == a;
        boolean y = q.offer(b);
        //@ check y && q.size() == 2;
    }

    public static void elementEmpty() {
        PriorityQueue<String> q = new PriorityQueue<String>();
        try {
            q.element();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void removeEmpty() {
        PriorityQueue<String> q = new PriorityQueue<String>();
        try {
            q.remove();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void offerNull(/*@ nullable */ String a) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        //@ assume a == null;
        try {
            q.offer(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void contains(String a, String b) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean x = q.contains(a);
        //@ check x;
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void removeAbsent(String a, String b) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.remove(b);
        //@ check !y && q.size() == 1;
    }

    public static void removePresent(String a) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        q.add(a);
        boolean x = q.remove(a);
        //@ check x && q.isEmpty();
    }

    public static void clear(String a) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        q.add(a);
        q.clear();
        boolean e = q.isEmpty();
        //@ check e;
    }

    public static void fromCollection(String a) {
        ArrayList<String> c = new ArrayList<>();
        c.add(a);
        PriorityQueue<String> q = new PriorityQueue<String>(c);
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        //@ check n == 1;
    }

    public static void fromNull(/*@ nullable */ ArrayList<String> c) {
        //@ assume c == null;
        try {
            new PriorityQueue<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIfNull(/*@ nullable */ java.util.function.Predicate<String> f) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        //@ assume f == null;
        try {
            q.removeIf(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIf(String a) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        q.add(a);
        boolean b = q.removeIf(s -> s.length() == 1);
        //@ check b == q.isEmpty();
    }

    public static void toArray(String a) {
        PriorityQueue<String> q = new PriorityQueue<String>();
        q.add(a);
        Object[] x = q.toArray();
        //@ check x.length == 1;
    }

    public static void comparator(Comparator<String> c) {
        PriorityQueue<String> q = new PriorityQueue<>(c);
        /*@ nullable */ Comparator<? super String> d = q.comparator();
        /*@ nullable */ Comparator<? super String> e = new PriorityQueue<String>().comparator();
        //@ check d == c && e == null;
    }

    public static void badCapacity(int n) {
        //@ assume n < 1;
        try {
            new PriorityQueue<String>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void copy(PriorityQueue<String> p) {
        PriorityQueue<String> q = new PriorityQueue<>(p);
        int n = q.size();
        //@ check n == p.size();
    }
}
