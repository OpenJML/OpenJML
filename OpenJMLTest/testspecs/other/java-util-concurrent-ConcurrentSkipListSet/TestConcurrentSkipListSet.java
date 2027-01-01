import java.util.concurrent.*;
import java.util.*;

public class TestConcurrentSkipListSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        comparator(null);
        ofCollection(List.of("a", "b"));
        ofSorted(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        add("a");
        ends(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        pollFirst(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        pollLast(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        pollEmpty();
        removeEnds(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        nearEmpty("a");
        near(new ConcurrentSkipListSet<String>(List.of("a", "b")), "a");
        views(new ConcurrentSkipListSet<String>(List.of("a", "b")), "a", "b");
        viewChange(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        descendingFirst(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        iterators(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        clear(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        firstOfEmpty();
        lastOfEmpty();
        removeFirstOfEmpty();
        addFirst(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        addLast(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        nullCollection(null);
        lowerNullOfEmpty(null);
        lowerNull(new ConcurrentSkipListSet<String>(List.of("a", "b")), null);
        copy(new ConcurrentSkipListSet<String>(List.of("a", "b")));
        System.out.println("DONE");
    }

    public static void empty() {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        boolean b = s.isEmpty();
        int n = s.size();
        /*@ nullable */ Comparator<? super String> c = s.comparator();
        //@ check b && n == 0 && c == null;
    }

    public static void comparator(/*@ nullable */ Comparator<String> c) {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>(c);
        /*@ nullable */ Comparator<? super String> d = s.comparator();
        //@ check d == c && s.isEmpty();
    }

    public static void ofCollection(List<String> c) {
        try {
            ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>(c);
            //@ check s.size() <= c.size();
        } catch (NullPointerException | ClassCastException e) {
        }
    }

    public static void ofSorted(ConcurrentSkipListSet<String> s) {
        ConcurrentSkipListSet<String> r = new ConcurrentSkipListSet<String>((SortedSet<String>) s);
        //@ check r.size() == s.size() && r.comparator() == s.comparator();
    }

    public static void add(String a) {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        boolean b = s.add(a);
        int n = s.size();
        //@ check b ==> n == 1;
    }

    public static void ends(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        String a = s.first();
        String b = s.last();
        String c = s.getFirst();
        String d = s.getLast();
        //@ check a == c && b == d;
    }

    public static void pollFirst(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        int n = s.size();
        String a = s.first();
        /*@ nullable */ String b = s.pollFirst();
        //@ check a == b && s.size() == n - 1;
    }

    public static void pollLast(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        int n = s.size();
        String a = s.last();
        /*@ nullable */ String b = s.pollLast();
        //@ check a == b && s.size() == n - 1;
    }

    public static void pollEmpty() {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        /*@ nullable */ String a = s.pollFirst();
        /*@ nullable */ String b = s.pollLast();
        //@ check a == null && b == null && s.isEmpty();
    }

    public static void removeEnds(ConcurrentSkipListSet<String> s) {
        //@ assume s.size() == 2;
        String a = s.first();
        String b = s.last();
        String c = s.removeFirst();
        String d = s.removeLast();
        //@ check a == c && b == d && s.isEmpty();
    }

    public static void nearEmpty(String a) {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        /*@ nullable */ String b = s.lower(a);
        /*@ nullable */ String c = s.floor(a);
        /*@ nullable */ String d = s.ceiling(a);
        /*@ nullable */ String e = s.higher(a);
        //@ check b == null && c == null && d == null && e == null;
    }

    public static void near(ConcurrentSkipListSet<String> s, String a) {
        /*@ nullable */ String b = s.floor(a);
        //@ check b != null ==> !s.isEmpty();
    }

    public static void views(ConcurrentSkipListSet<String> s, String a, String b) {
        int n = s.headSet(b).size();
        int m = s.tailSet(a, false).size();
        int k = s.subSet(a, b).size();
        int d = s.descendingSet().size();
        //@ check n <= s.size() && m <= s.size() && k <= s.size() && d == s.size();
    }

    public static void viewChange(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        NavigableSet<String> d = s.descendingSet();
        d.clear();
        boolean b = d.isEmpty();
        //@ check b;
    }

    public static void descendingFirst(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        String a = s.last();
        String b = s.descendingSet().first();
        //@ check a == b;
    }

    public static void iterators(ConcurrentSkipListSet<String> s) {
        //@ assume !s.isEmpty();
        Iterator<String> i = s.descendingIterator();
        //@ check i != null;
    }

    public static void clear(ConcurrentSkipListSet<String> s) {
        s.clear();
        //@ check s.isEmpty();
    }

    public static void firstOfEmpty() {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        try {
            s.first();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void lastOfEmpty() {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        try {
            s.last();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void removeFirstOfEmpty() {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        try {
            s.removeFirst();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void addFirst(ConcurrentSkipListSet<String> s) {
        try {
            s.addFirst("a");
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void addLast(ConcurrentSkipListSet<String> s) {
        try {
            s.addLast("a");
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullCollection(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            new ConcurrentSkipListSet<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerNullOfEmpty(/*@ nullable */ String a) {
        ConcurrentSkipListSet<String> s = new ConcurrentSkipListSet<String>();
        //@ assume a == null;
        try {
            /*@ nullable */ String b = s.lower(a);
            //@ check b == null;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerNull(ConcurrentSkipListSet<String> s, /*@ nullable */ String a) {
        //@ assume !s.isEmpty() && s.comparator() == null && a == null;
        //-RAC@ assume s.nullQueryThrows; // a set with the natural order
        try {
            s.lower(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(ConcurrentSkipListSet<String> s) {
        ConcurrentSkipListSet<String> x = s.clone();
        //@ check x != s && x.size() == s.size();
    }
}
