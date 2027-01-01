import java.util.Comparator;
import java.util.Map;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.*;

/** Tests of TreeMap. Each wrong_ method has one claim that is false. */
public class TestTreeMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        noArgs();
        wrong_noArgs();
        nullComparator();
        wrong_nullComparator();
        fromMap(new TreeMap<String,String>());
        wrong_fromMap(new TreeMap<String,String>());
        fromSortedMap(new TreeMap<String,String>());
        wrong_fromSortedMap(new TreeMap<String,String>());
        empty();
        comparator(null);
        put("a", 1);
        ofMap(Map.of("a", 1));
        ofSorted(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        firstKey(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        entriesOfEmpty();
        pollFirstEntry(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        nearEmpty("a");
        near(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)), "b");
        views(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)), "a", "b");
        keySets(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        firstKeyOfEmpty();
        lastKeyOfEmpty();
        putFirst(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        putLast(new TreeMap<String,Integer>(Map.of("a", 1, "b", 2)));
        nullMap(null);
        lowerKeyNull("a", 1);
        copy(new TreeMap<String,Integer>(Map.of("a", 1)));
        System.out.println("END");
    }

    public static void noArgs() {
        TreeMap<String,String> t = new TreeMap<String,String>();
        //@ check t.size() == 0;
    }

    public static void wrong_noArgs() {
        TreeMap<String,String> t = new TreeMap<String,String>();
        //@ check t.size() != 0;
    }

    public static void nullComparator() {
        TreeMap<String,String> t = new TreeMap<String,String>((Comparator<String>) null);
        //@ check t.size() == 0;
    }

    public static void wrong_nullComparator() {
        TreeMap<String,String> t = new TreeMap<String,String>((Comparator<String>) null);
        //@ check t.size() != 0;
    }

    public static void fromMap(Map<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() <= m.size();
    }

    public static void wrong_fromMap(Map<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() < m.size();
    }

    public static void fromSortedMap(SortedMap<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() == m.size();
    }

    public static void wrong_fromSortedMap(SortedMap<String,String> m) {
        TreeMap<String,String> t = new TreeMap<String,String>(m);
        //@ check t.size() != m.size();
    }

    public static void empty() {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        boolean b = m.isEmpty();
        int n = m.size();
        /*@ nullable */ Comparator<? super String> c = m.comparator();
        //@ check b && n == 0 && c == null;
    }

    public static void comparator(/*@ nullable */ Comparator<String> c) {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>(c);
        /*@ nullable */ Comparator<? super String> d = m.comparator();
        //@ check d == c && m.isEmpty();
    }

    public static void put(String k, Integer v) {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        m.put(k, v);
        /*@ nullable */ Integer x = m.get(k);
        int n = m.size();
        //@ check x == v && n == 1;
    }

    public static void ofMap(Map<String,Integer> p) {
        try {
            TreeMap<String,Integer> m = new TreeMap<String,Integer>(p);
            //@ check m.size() <= p.size();
        } catch (NullPointerException | ClassCastException e) {
        }
    }

    public static void ofSorted(TreeMap<String,Integer> m) {
        TreeMap<String,Integer> p = new TreeMap<String,Integer>((SortedMap<String,Integer>) m);
        //@ check p.size() == m.size() && p.comparator() == m.comparator();
    }

    public static void firstKey(TreeMap<String,Integer> m) {
        //@ assume !m.isEmpty();
        String k = m.firstKey();
        String l = m.lastKey();
        boolean b = m.containsKey(k) && m.containsKey(l);
        //@ check b;
    }

    public static void entriesOfEmpty() {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        /*@ nullable */ Map.Entry<String,Integer> a = m.firstEntry();
        /*@ nullable */ Map.Entry<String,Integer> b = m.lastEntry();
        /*@ nullable */ Map.Entry<String,Integer> c = m.pollFirstEntry();
        /*@ nullable */ Map.Entry<String,Integer> d = m.pollLastEntry();
        //@ check a == null && b == null && c == null && d == null && m.isEmpty();
    }

    public static void pollFirstEntry(TreeMap<String,Integer> m) {
        //@ assume !m.isEmpty();
        int n = m.size();
        /*@ nullable */ Map.Entry<String,Integer> e = m.pollFirstEntry();
        //@ check e != null && m.size() == n - 1;
    }

    public static void nearEmpty(String k) {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        /*@ nullable */ String a = m.lowerKey(k);
        /*@ nullable */ String b = m.floorKey(k);
        /*@ nullable */ Map.Entry<String,Integer> c = m.ceilingEntry(k);
        /*@ nullable */ Map.Entry<String,Integer> d = m.higherEntry(k);
        //@ check a == null && b == null && c == null && d == null;
    }

    public static void near(TreeMap<String,Integer> m, String k) {
        /*@ nullable */ String a = m.floorKey(k);
        if (a != null) {
            boolean b = m.containsKey(a);
            //@ check b;
        }
    }

    public static void views(TreeMap<String,Integer> m, String a, String b) {
        int n = m.headMap(b).size();
        int k = m.tailMap(a, false).size();
        int l = m.subMap(a, b).size();
        int d = m.descendingMap().size();
        //@ check n <= m.size() && k <= m.size() && l <= m.size() && d == m.size();
    }

    public static void keySets(TreeMap<String,Integer> m) {
        int n = m.navigableKeySet().size();
        int k = m.descendingKeySet().size();
        int l = m.keySet().size();
        //@ check n == m.size() && k == m.size() && l == m.size();
    }

    public static void firstKeyOfEmpty() {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        try {
            m.firstKey();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void lastKeyOfEmpty() {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        try {
            m.lastKey();
            //@ unreachable;
        } catch (NoSuchElementException e) {
        }
    }

    public static void putFirst(TreeMap<String,Integer> m) {
        try {
            m.putFirst("a", 1);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void putLast(TreeMap<String,Integer> m) {
        try {
            m.putLast("a", 1);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void nullMap(/*@ nullable */ Map<String,Integer> p) {
        //@ assume p == null;
        try {
            new TreeMap<String,Integer>(p);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void lowerKeyNull(String k, Integer v) {
        TreeMap<String,Integer> m = new TreeMap<String,Integer>();
        m.put(k, v);
        try {
            m.lowerKey(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(TreeMap<String,Integer> m) {
        Object x = m.clone();
        //@ check x instanceof TreeMap && ((TreeMap<?,?>) x).size() == m.size();
    }
}
