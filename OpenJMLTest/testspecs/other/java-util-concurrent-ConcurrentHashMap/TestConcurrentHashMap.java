import java.util.concurrent.*;
import java.util.*;
import java.util.function.*;

public class TestConcurrentHashMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        getOrDefault("a", 1, 2);
        putIfAbsent("a", 1);
        putIfAbsentPresent(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        removeKeyValue(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1);
        removeOther(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        replacePresent(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        replaceValue(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1, 2);
        mergeRemove(new ConcurrentHashMap<String,Integer>(Map.of("a", 1)), "a", 1);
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
        putNull(null);
        getNull(null);
        capacity(3);
        badCapacity(-1);
        badLoad(0f);
        copy("a", 1);
        mappingCount("a", 1);
        contains("a", 1);
        bulkNull(null);
        bulk();
        newKeySet("a");
        badConcurrency(0);
        System.out.println("DONE");
    }

    public static void empty() {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        boolean e = m.isEmpty();
        int n = m.size();
        /*@ nullable */ Integer x = m.get("a");
        //@ check e && n == 0 && x == null;
    }

    public static void getOrDefault(String k, Integer v, Integer d) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.getOrDefault(k, d);
        //@ check x == d;
        m.put(k, v);
        /*@ nullable */ Integer y = m.getOrDefault(k, d);
        //@ check y == v;
    }

    public static void putIfAbsent(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.putIfAbsent(k, v);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == null && y == v && m.size() == 1;
    }

    public static void putIfAbsentPresent(ConcurrentHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.putIfAbsent(k, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == v && m.size() == n;
    }

    public static void removeKeyValue(ConcurrentHashMap<String,Integer> m, String k, Integer v) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.remove(k, v);
        //@ check b && m.size() == n - 1 && !m.containsKey(k);
    }

    public static void removeOther(ConcurrentHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //-RAC@ assume !Collection.nullequals(v, w);
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.remove(k, w);
        //@ check !b && m.size() == n && m.containsKey(k);
    }

    public static void replacePresent(ConcurrentHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.replace(k, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == w && m.size() == n;
    }

    public static void replaceValue(ConcurrentHashMap<String,Integer> m, String k, Integer v, Integer w) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        boolean b = m.replace(k, v, w);
        /*@ nullable */ Integer y = m.get(k);
        //@ check b && y == w && m.size() == n;
    }

    public static void mergeRemove(ConcurrentHashMap<String,Integer> m, String k, Integer v) {
        //@ assume m.containsKey(k) && m.get(k) == v;
        int n = m.size();
        /*@ nullable */ Integer x = m.merge(k, v, (i, j) -> null);
        boolean b = m.containsKey(k);
        //@ check x == null ==> !b;
    }

    public static void removeFromEmpty(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        boolean b = m.remove(k, v);
        //@ check !b && m.isEmpty();
    }

    public static void replaceAbsent(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.replace(k, v);
        //@ check x == null && m.isEmpty();
    }

    public static void computeIfAbsent(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        m.put(k, v);
        /*@ nullable */ Integer x = m.computeIfAbsent(k, s -> s.length());
        //@ check x == v && m.size() == 1;
    }

    public static void computeIfAbsentNew(String k) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.computeIfAbsent(k, s -> 5);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x != null ==> y == x;
    }

    public static void computeIfPresent(String k) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.computeIfPresent(k, (s, i) -> i + 1);
        //@ check x == null && m.isEmpty();
    }

    public static void compute(String k) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.compute(k, (s, i) -> 5);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == y;
    }

    public static void merge(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        /*@ nullable */ Integer x = m.merge(k, v, (i, j) -> i + j);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == v && y == v && m.size() == 1;
    }

    public static void clear(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        m.put(k, v);
        m.clear();
        boolean b = m.containsKey(k);
        //@ check m.isEmpty() && !b;
    }

    public static void forEachNull(/*@ nullable */ BiConsumer<String,Integer> f) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.forEach(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void replaceAllNull(/*@ nullable */ BiFunction<String,Integer,Integer> f) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.replaceAll(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void computeNull(/*@ nullable */ BiFunction<String,Integer,Integer> f) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume f == null;
        try {
            m.compute("a", f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mergeNull(/*@ nullable */ Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume v == null;
        try {
            m.merge("a", v, (i, j) -> i);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void putNull(/*@ nullable */ Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume v == null;
        try {
            m.put("a", v);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void getNull(/*@ nullable */ String k) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        //@ assume k == null;
        try {
            m.get(k);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void capacity(int n) {
        //@ assume 0 <= n < 1000;
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>(n);
        ConcurrentHashMap<String,Integer> p = new ConcurrentHashMap<String,Integer>(n, 0.5f);
        boolean b = m.isEmpty() && p.isEmpty();
        //@ check b;
    }

    public static void badCapacity(int n) {
        //@ assume n < 0;
        try {
            new ConcurrentHashMap<String,Integer>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLoad(float f) {
        //@ assume f == 0;
        try {
            new ConcurrentHashMap<String,Integer>(3, f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void copy(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<String,Integer>();
        m.put(k, v);
        ConcurrentHashMap<String,Integer> p = new ConcurrentHashMap<String,Integer>(m);
        /*@ nullable */ Integer x = p.get(k);
        //@ check p.size() == 1 && x == v;
    }

    public static void mappingCount(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<>();
        m.put(k, v);
        long n = m.mappingCount();
        boolean b = m.keys().hasMoreElements();
        boolean c = m.elements().hasMoreElements();
        //@ check n == 1 && b && c;
    }

    public static void contains(String k, Integer v) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<>();
        m.put(k, v);
        boolean b = m.contains(v);
        boolean c = m.containsValue(v);
        //@ check b && c;
    }

    public static void bulkNull(/*@ nullable */ BiConsumer<String,Integer> f) {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<>();
        //@ assume f == null;
        try {
            m.forEach(1, f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void bulk() {
        ConcurrentHashMap<String,Integer> m = new ConcurrentHashMap<>();
        m.put("a", 1);
        m.forEach(1, (k, v) -> { });
        m.forEachKey(1, k -> { });
        m.forEachValue(1, v -> { });
        m.forEachEntry(1, e -> { });
        /*@ nullable */ Integer s = m.search(1, (k, v) -> v);
        /*@ nullable */ Integer r = m.reduceValues(1, (i, j) -> i + j);
        int n = m.reduceValuesToInt(1, v -> v, 0, (i, j) -> i + j);
    }

    public static void newKeySet(String a) {
        ConcurrentHashMap.KeySetView<String,Boolean> s = ConcurrentHashMap.newKeySet();
        boolean b = s.isEmpty();
        //@ check b;
        boolean c = s.add(a);
        boolean d = s.contains(a);
        //@ check d;
    }

    public static void badConcurrency(int n) {
        //@ assume n <= 0;
        try {
            new ConcurrentHashMap<String,Integer>(1, 0.5f, n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
