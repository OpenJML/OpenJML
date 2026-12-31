import java.util.*;
import java.util.function.*;

public class TestWeakHashMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        getOrDefault("a", 1, 2);
        putIfAbsent("a", 1);
        putIfAbsentPresent(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        removeKeyValue(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1);
        removeOther(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        replacePresent(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        replaceValue(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        mergeRemove(new WeakHashMap<String,Integer>(Map.of("a", 1)), "a", 1);
        removeFromEmpty("a", 1);
        replaceAbsent("a", 1);
        computeIfAbsent("a", 1);
        computeIfAbsentNew("a");
        computeIfPresent("a");
        compute("a");
        merge("a", 1);
        clear("a", 1);
        forEachNull(null);
        replaceAllNull(null);
        computeNull(null);
        mergeNull(null);
        nulls(null, null);
        capacity(3);
        badCapacity(-1);
        badLoad(0f);
        copy("a", 1);
        System.out.println("DONE");
    }

    public static void empty() {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        boolean e = m.isEmpty();
        int n = m.size();
        /*@ nullable */ Integer x = m.get("a");
        //@ check e && n == 0 && x == null;
    }

    public static void getOrDefault(String k, Integer v, Integer d) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.getOrDefault(k, d);
        //@ check x == d;
        m.put(k, v);
        /*@ nullable */ Integer y = m.getOrDefault(k, d);
        //@ check y == v;
    }

    public static void putIfAbsent(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.putIfAbsent(k, v);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == null && y == v && m.size() == 1;
    }

    public static void putIfAbsentPresent(WeakHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.putIfAbsent(k, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == v && m.size() == n;
    }

    public static void removeKeyValue(WeakHashMap<String,Integer> m, String k, Integer v) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.remove(k, v);
        //@ check b && m.size() == n - 1 && !m.containsKey(k);
    }

    public static void removeOther(WeakHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //-RAC@ assume !Collection.nullequals(v, w);
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.remove(k, w);
        //@ check !b && m.size() == n && m.containsKey(k);
    }

    public static void replacePresent(WeakHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.replace(k, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == w && m.size() == n;
    }

    public static void replaceValue(WeakHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.replace(k, v, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check b && y == w && m.size() == n;
    }

    public static void mergeRemove(WeakHashMap<String,Integer> m, String k, Integer v) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.merge(k, v, (i, j) -> null);
        boolean b = m.containsKey(k);
        //@ check x == null ==> !b;
    }

    public static void removeFromEmpty(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        boolean b = m.remove(k, v);
        //@ check !b && m.isEmpty();
    }

    public static void replaceAbsent(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.replace(k, v);
        //@ check x == null && m.isEmpty();
    }

    public static void computeIfAbsent(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        m.put(k, v);
        /*@ nullable */ Integer x = m.computeIfAbsent(k, s -> s.length());
        //@ check x == v && m.size() == 1;
    }

    public static void computeIfAbsentNew(String k) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.computeIfAbsent(k, s -> 5);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x != null ==> y == x;
    }

    public static void computeIfPresent(String k) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.computeIfPresent(k, (s, i) -> i + 1);
        //@ check x == null && m.isEmpty();
    }

    public static void compute(String k) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.compute(k, (s, i) -> 5);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == y;
    }

    public static void merge(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.merge(k, v, (i, j) -> i + j);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == v && m.size() == 1;
    }

    public static void clear(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        m.put(k, v);
        m.clear();
        boolean b = m.containsKey(k);
        //@ check m.isEmpty() && !b;
    }

    public static void forEachNull(/*@ nullable */ BiConsumer<String,Integer> f) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.forEach(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void replaceAllNull(/*@ nullable */ BiFunction<String,Integer,Integer> f) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.replaceAll(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void computeNull(/*@ nullable */ BiFunction<String,Integer,Integer> f) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.compute("a", f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mergeNull(/*@ nullable */ Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        //@ assume v == null;
        try {
            m.merge("a", v, (i, j) -> i);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nulls(/*@ nullable */ String k, /*@ nullable */ Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        //@ assume k == null && v == null;
        m.put(k, v);
        boolean b = m.containsKey(k);
        /*@ nullable */ Integer x = m.getOrDefault(k, 3);
        //@ check b && x == null && m.size() == 1;
    }

    public static void capacity(int n) {
        //@ assume 0 <= n < 1000;
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>(n);
        WeakHashMap<String,Integer> p = new WeakHashMap<String,Integer>(n, 0.5f);
        boolean b = m.isEmpty() && p.isEmpty();
        //@ check b;
    }

    public static void badCapacity(int n) {
        //@ assume n < 0;
        try {
            new WeakHashMap<String,Integer>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLoad(float f) {
        //@ assume f == 0;
        try {
            new WeakHashMap<String,Integer>(3, f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void copy(String k, Integer v) {
        WeakHashMap<String,Integer> m = new WeakHashMap<String,Integer>();
        m.put(k, v);
        WeakHashMap<String,Integer> p = new WeakHashMap<String,Integer>(m);
        /*@ nullable */ Integer x = p.get(k);
        //@ check p.size() == 1 && x == v;
    }
}
