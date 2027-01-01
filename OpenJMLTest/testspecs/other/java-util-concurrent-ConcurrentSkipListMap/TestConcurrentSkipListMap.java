import java.util.concurrent.*;
import java.util.*;

public class TestConcurrentSkipListMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        comparator(null);
        put("a", 1);
        ofMap(Map.of("a", 1));
        ofSorted(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        firstKey(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        entriesOfEmpty();
        pollFirstEntry(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        nearEmpty("a");
        near(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)), "b");
        views(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)), "a", "b");
        keySets(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        firstKeyOfEmpty();
        lastKeyOfEmpty();
        putFirst(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        putLast(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1, "b", 2)));
        nullMap(null);
        lowerKeyNull("a", 1);
        copy(new ConcurrentSkipListMap<String,Integer>(Map.of("a", 1)));
        System.out.println("DONE");
    }

    public static void empty() {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        boolean b = m.isEmpty();
        int n = m.size();
        /*@ nullable */ Comparator<? super String> c = m.comparator();
        //@ check b && n == 0 && c == null;
    }

    public static void comparator(/*@ nullable */ Comparator<String> c) {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>(c);
        /*@ nullable */ Comparator<? super String> d = m.comparator();
        //@ check d == c && m.isEmpty();
    }

    public static void put(String k, Integer v) {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        m.put(k, v);
        /*@ nullable */ Integer x = m.get(k);
        int n = m.size();
        //@ check x == v && n == 1;
    }

    public static void ofMap(Map<String,Integer> p) {
        try {
            ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>(p);
            //@ check m.size() <= p.size();
        } catch (NullPointerException | ClassCastException e) {
        }
    }

    public static void ofSorted(ConcurrentSkipListMap<String,Integer> m) {
        ConcurrentSkipListMap<String,Integer> p = new ConcurrentSkipListMap<String,Integer>((SortedMap<String,Integer>) m);
        //@ check p.size() == m.size() && p.comparator() == m.comparator();
    }

    public static void firstKey(ConcurrentSkipListMap<String,Integer> m) {
        //@ assume !m.isEmpty();
        String k = m.firstKey();
        String l = m.lastKey();
        boolean b = m.containsKey(k) && m.containsKey(l);
        //@ check b;
    }

    public static void entriesOfEmpty() {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        /*@ nullable */ Map.Entry<String,Integer> a = m.firstEntry();
        /*@ nullable */ Map.Entry<String,Integer> b = m.lastEntry();
        /*@ nullable */ Map.Entry<String,Integer> c = m.pollFirstEntry();
        /*@ nullable */ Map.Entry<String,Integer> d = m.pollLastEntry();
        //@ check a == null && b == null && c == null && d == null && m.isEmpty();
    }

    public static void pollFirstEntry(ConcurrentSkipListMap<String,Integer> m) {
        //@ assume !m.isEmpty();
        int n = m.size();
        /*@ nullable */ Map.Entry<String,Integer> e = m.pollFirstEntry();
        //@ check e != null && m.size() == n - 1;
    }

    public static void nearEmpty(String k) {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        /*@ nullable */ String a = m.lowerKey(k);
        /*@ nullable */ String b = m.floorKey(k);
        /*@ nullable */ Map.Entry<String,Integer> c = m.ceilingEntry(k);
        /*@ nullable */ Map.Entry<String,Integer> d = m.higherEntry(k);
        //@ check a == null && b == null && c == null && d == null;
    }

    public static void near(ConcurrentSkipListMap<String,Integer> m, String k) {
        /*@ nullable */ String a = m.floorKey(k);
        if (a != null) {
            boolean b = m.containsKey(a);
            //@ check b;
        }
    }

    public static void views(ConcurrentSkipListMap<String,Integer> m, String a, String b) {
        int n = m.headMap(b).size();
        int k = m.tailMap(a, false).size();
        int l = m.subMap(a, b).size();
        int d = m.descendingMap().size();
        //@ check n <= m.size() && k <= m.size() && l <= m.size() && d == m.size();
    }

    public static void keySets(ConcurrentSkipListMap<String,Integer> m) {
        int n = m.navigableKeySet().size();
        int k = m.descendingKeySet().size();
        int l = m.keySet().size();
        //@ check n == m.size() && k == m.size() && l == m.size();
    }

    public static void firstKeyOfEmpty() {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        try {
            m.firstKey();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void lastKeyOfEmpty() {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        try {
            m.lastKey();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void putFirst(ConcurrentSkipListMap<String,Integer> m) {
        try {
            m.putFirst("a", 1);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void putLast(ConcurrentSkipListMap<String,Integer> m) {
        try {
            m.putLast("a", 1);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullMap(/*@ nullable */ Map<String,Integer> p) {
        //@ assume p == null;
        try {
            new ConcurrentSkipListMap<String,Integer>(p);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerKeyNull(String k, Integer v) {
        ConcurrentSkipListMap<String,Integer> m = new ConcurrentSkipListMap<String,Integer>();
        m.put(k, v);
        try {
            m.lowerKey(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(ConcurrentSkipListMap<String,Integer> m) {
        ConcurrentSkipListMap<String,Integer> x = m.clone();
        //@ check x != m && x.size() == m.size();
    }
}
