import java.util.concurrent.*;
import java.util.*;

public class TestConcurrentLinkedDeque {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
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
        ends("a", "b");
        stack("a", "b");
        occurrences("a");
        System.out.println("DONE");
    }

    public static void empty() {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        boolean e = q.isEmpty();
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        /*@ nullable */ String r = q.poll();
        //@ check e && n == 0 && p == null && r == null;
    }

    public static void offer(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        boolean x = q.offer(a);
        //@ check x && q.size() == 1;
        /*@ nullable */ String p = q.peek();
        //@ check p == a;
        boolean y = q.offer(b);
        //@ check y && q.size() == 2;
    }

    public static void order(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.add(a);
        q.add(b);
        /*@ nullable */ String x = q.poll();
        //@ check x == a && q.size() == 1;
        /*@ nullable */ String y = q.peek();
        //@ check y == b;
    }

    public static void elementEmpty() {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        try {
            q.element();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void removeEmpty() {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        try {
            q.remove();
            //@ unreachable;
        } catch (NoSuchElementException e) {
            //@ check q.isEmpty();
        }
    }

    public static void offerNull(/*@ nullable */ String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        //@ assume a == null;
        try {
            q.offer(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void contains(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean x = q.contains(a);
        //@ check x;
        boolean y = q.contains(b);
        //@ check !y;
    }

    public static void removeAbsent(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        //@ assume !a.equals(b);
        q.add(a);
        boolean y = q.remove(b);
        //@ check !y && q.size() == 1;
    }

    public static void removePresent(String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.add(a);
        boolean x = q.remove(a);
        //@ check x && q.isEmpty();
    }

    public static void clear(String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.add(a);
        q.clear();
        boolean e = q.isEmpty();
        //@ check e;
    }

    public static void fromCollection(String a) {
        ArrayList<String> c = new ArrayList<>();
        c.add(a);
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>(c);
        int n = q.size();
        /*@ nullable */ String p = q.peek();
        //@ check n == 1 && p == a;
    }

    public static void fromNull(/*@ nullable */ ArrayList<String> c) {
        //@ assume c == null;
        try {
            new ConcurrentLinkedDeque<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIfNull(/*@ nullable */ java.util.function.Predicate<String> f) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        //@ assume f == null;
        try {
            q.removeIf(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void removeIf(String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.add(a);
        boolean b = q.removeIf(s -> s.length() == 1);
        //@ check b == q.isEmpty();
    }

    public static void toArray(String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.add(a);
        Object[] x = q.toArray();
        //@ check x.length == 1;
    }

    public static void ends(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.addFirst(a);
        q.addFirst(b);
        String x = q.getFirst();
        String y = q.getLast();
        //@ check x == b && y == a;
        String z = q.removeLast();
        //@ check z == a && q.size() == 1;
    }

    public static void stack(String a, String b) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.push(a);
        q.push(b);
        String x = q.pop();
        /*@ nullable */ String y = q.pollFirst();
        /*@ nullable */ String z = q.pollLast();
        //@ check x == b && y == a && z == null;
    }

    public static void occurrences(String a) {
        ConcurrentLinkedDeque<String> q = new ConcurrentLinkedDeque<String>();
        q.offerFirst(a);
        q.offerLast(a);
        boolean x = q.removeFirstOccurrence(a);
        boolean y = q.removeLastOccurrence(a);
        boolean z = q.removeLastOccurrence(a);
        //@ check x && y && !z && q.isEmpty();
    }
}
