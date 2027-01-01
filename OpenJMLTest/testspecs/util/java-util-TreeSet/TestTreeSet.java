import java.util.Comparator;
import java.util.TreeSet;
import java.util.*;

/** Tests of TreeSet. Each wrong_ method has one claim that is false. */
public class TestTreeSet {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        wrong_null();
        empty();
        comparator(null);
        ofCollection(List.of("a", "b"));
        ofSorted(new TreeSet<String>(List.of("a", "b")));
        add("a");
        ends(new TreeSet<String>(List.of("a", "b")));
        pollFirst(new TreeSet<String>(List.of("a", "b")));
        pollLast(new TreeSet<String>(List.of("a", "b")));
        pollEmpty();
        removeEnds(new TreeSet<String>(List.of("a", "b")));
        nearEmpty("a");
        near(new TreeSet<String>(List.of("a", "b")), "a");
        views(new TreeSet<String>(List.of("a", "b")), "a", "b");
        viewChange(new TreeSet<String>(List.of("a", "b")));
        descendingFirst(new TreeSet<String>(List.of("a", "b")));
        iterators(new TreeSet<String>(List.of("a", "b")));
        clear(new TreeSet<String>(List.of("a", "b")));
        firstOfEmpty();
        lastOfEmpty();
        removeFirstOfEmpty();
        addFirst(new TreeSet<String>(List.of("a", "b")));
        addLast(new TreeSet<String>(List.of("a", "b")));
        nullCollection(null);
        lowerNullOfEmpty(null);
        lowerNull(new TreeSet<String>(List.of("a", "b")), null);
        copy(new TreeSet<String>(List.of("a", "b")));
        System.out.println("END");
    }

    public static void wrong_null() {
        TreeSet<String> s = new TreeSet<String>((Comparator<String>) null);
        //@ check s == null;
    }

    public static void empty() {
        TreeSet<String> s = new TreeSet<String>();
        boolean b = s.isEmpty();
        int n = s.size();
        /*@ nullable */ Comparator<? super String> c = s.comparator();
        //@ check b && n == 0 && c == null;
    }

    public static void comparator(/*@ nullable */ Comparator<String> c) {
        TreeSet<String> s = new TreeSet<String>(c);
        /*@ nullable */ Comparator<? super String> d = s.comparator();
        //@ check d == c && s.isEmpty();
    }

    public static void ofCollection(List<String> c) {
        try {
            TreeSet<String> s = new TreeSet<String>(c);
            //@ check s.size() <= c.size();
        } catch (NullPointerException | ClassCastException e) {
        }
    }

    public static void ofSorted(TreeSet<String> s) {
        TreeSet<String> r = new TreeSet<String>((SortedSet<String>) s);
        //@ check r.size() == s.size() && r.comparator() == s.comparator();
    }

    public static void add(String a) {
        TreeSet<String> s = new TreeSet<String>();
        boolean b = s.add(a);
        int n = s.size();
        //@ check b ==> n == 1;
    }

    public static void ends(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        String a = s.first();
        String b = s.last();
        String c = s.getFirst();
        String d = s.getLast();
        //@ check a == c && b == d;
    }

    public static void pollFirst(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        int n = s.size();
        String a = s.first();
        /*@ nullable */ String b = s.pollFirst();
        //@ check a == b && s.size() == n - 1;
    }

    public static void pollLast(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        int n = s.size();
        String a = s.last();
        /*@ nullable */ String b = s.pollLast();
        //@ check a == b && s.size() == n - 1;
    }

    public static void pollEmpty() {
        TreeSet<String> s = new TreeSet<String>();
        /*@ nullable */ String a = s.pollFirst();
        /*@ nullable */ String b = s.pollLast();
        //@ check a == null && b == null && s.isEmpty();
    }

    public static void removeEnds(TreeSet<String> s) {
        //@ assume s.size() == 2;
        String a = s.first();
        String b = s.last();
        String c = s.removeFirst();
        String d = s.removeLast();
        //@ check a == c && b == d && s.isEmpty();
    }

    public static void nearEmpty(String a) {
        TreeSet<String> s = new TreeSet<String>();
        /*@ nullable */ String b = s.lower(a);
        /*@ nullable */ String c = s.floor(a);
        /*@ nullable */ String d = s.ceiling(a);
        /*@ nullable */ String e = s.higher(a);
        //@ check b == null && c == null && d == null && e == null;
    }

    public static void near(TreeSet<String> s, String a) {
        /*@ nullable */ String b = s.floor(a);
        //@ check b != null ==> !s.isEmpty();
    }

    public static void views(TreeSet<String> s, String a, String b) {
        int n = s.headSet(b).size();
        int m = s.tailSet(a, false).size();
        int k = s.subSet(a, b).size();
        int d = s.descendingSet().size();
        //@ check n <= s.size() && m <= s.size() && k <= s.size() && d == s.size();
    }

    public static void viewChange(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        NavigableSet<String> d = s.descendingSet();
        d.clear();
        boolean b = d.isEmpty();
        //@ check b;
    }

    public static void descendingFirst(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        String a = s.last();
        String b = s.descendingSet().first();
        //@ check a == b;
    }

    public static void iterators(TreeSet<String> s) {
        //@ assume !s.isEmpty();
        Iterator<String> i = s.descendingIterator();
        //@ check i != null;
    }

    public static void clear(TreeSet<String> s) {
        s.clear();
        //@ check s.isEmpty();
    }

    public static void firstOfEmpty() {
        TreeSet<String> s = new TreeSet<String>();
        try {
            s.first();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void lastOfEmpty() {
        TreeSet<String> s = new TreeSet<String>();
        try {
            s.last();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void removeFirstOfEmpty() {
        TreeSet<String> s = new TreeSet<String>();
        try {
            s.removeFirst();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void addFirst(TreeSet<String> s) {
        try {
            s.addFirst("a");
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void addLast(TreeSet<String> s) {
        try {
            s.addLast("a");
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullCollection(/*@ nullable */ Collection<String> c) {
        //@ assume c == null;
        try {
            new TreeSet<String>(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerNullOfEmpty(/*@ nullable */ String a) {
        TreeSet<String> s = new TreeSet<String>();
        //@ assume a == null;
        try {
            /*@ nullable */ String b = s.lower(a);
            //@ check b == null;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerNull(TreeSet<String> s, /*@ nullable */ String a) {
        //@ assume !s.isEmpty() && s.comparator() == null && a == null;
        //-RAC@ assume s.nullQueryThrows; // a set with the natural order
        try {
            s.lower(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(TreeSet<String> s) {
        Object x = s.clone();
        //@ check x instanceof TreeSet && ((TreeSet<?>) x).size() == s.size();
    }
}
