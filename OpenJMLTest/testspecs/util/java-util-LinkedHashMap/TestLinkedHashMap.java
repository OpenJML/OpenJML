import java.util.*;

public class TestLinkedHashMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        capacity(3);
        badCapacity(-1);
        badCapacity2(-1);
        badCapacity3(-1);
        badNumber(-1);
        nullMap(null);
        ofMap(new LinkedHashMap<String,Integer>(Map.of("a", 1)));
        put("a", 1);
        putFirst(new LinkedHashMap<String,Integer>(Map.of("a", 1)), "a", 2);
        putLast(new LinkedHashMap<String,Integer>(Map.of("a", 1)), "b", 2);
        entriesOfEmpty();
        sequenced(new LinkedHashMap<String,Integer>(Map.of("a", 1)));
        System.out.println("DONE");
    }

    public static void empty() {
        LinkedHashMap<String,Integer> m = new LinkedHashMap<String,Integer>();
        boolean b = m.isEmpty();
        //@ check b && m.size() == 0;
    }

    public static void capacity(int n) {
        //@ assume 0 <= n < 1000;
        LinkedHashMap<String,Integer> m = new LinkedHashMap<String,Integer>(n);
        LinkedHashMap<String,Integer> p = new LinkedHashMap<String,Integer>(n, 0.5f);
        LinkedHashMap<String,Integer> r = new LinkedHashMap<String,Integer>(n, 0.5f, true);
        LinkedHashMap<String,Integer> u = LinkedHashMap.newLinkedHashMap(n);
        boolean b = m.isEmpty() && p.isEmpty() && r.isEmpty() && u.isEmpty();
        //@ check b;
    }

    public static void badCapacity(int n) {
        //@ assume n < 0;
        try {
            new LinkedHashMap<String,Integer>(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badCapacity2(int n) {
        //@ assume n < 0;
        try {
            new LinkedHashMap<String,Integer>(n, 0.5f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badCapacity3(int n) {
        //@ assume n < 0;
        try {
            new LinkedHashMap<String,Integer>(n, 0.5f, true);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badNumber(int n) {
        //@ assume n < 0;
        try {
            LinkedHashMap.newLinkedHashMap(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullMap(/*@ nullable */ Map<String,Integer> p) {
        //@ assume p == null;
        try {
            new LinkedHashMap<String,Integer>(p);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofMap(LinkedHashMap<String,Integer> m) {
        LinkedHashMap<String,Integer> p = new LinkedHashMap<String,Integer>(m);
        //@ check p.size() == m.size();
    }

    public static void put(String k, Integer v) {
        LinkedHashMap<String,Integer> m = new LinkedHashMap<String,Integer>();
        m.put(k, v);
        /*@ nullable */ Integer x = m.get(k);
        int n = m.size();
        //@ check x == v && n == 1;
    }

    public static void putFirst(LinkedHashMap<String,Integer> m, String k, Integer v) {
        try {
            m.putFirst(k, v);
            /*@ nullable */ Integer x = m.get(k);
            //@ check x == v;
        } catch (RuntimeException e) {
        }
    }

    public static void putLast(LinkedHashMap<String,Integer> m, String k, Integer v) {
        int n = m.size();
        try {
            m.putLast(k, v);
            //@ check m.size() >= n;
        } catch (RuntimeException e) {
        }
    }

    public static void entriesOfEmpty() {
        LinkedHashMap<String,Integer> m = new LinkedHashMap<String,Integer>();
        /*@ nullable */ Map.Entry<String,Integer> a = m.firstEntry();
        /*@ nullable */ Map.Entry<String,Integer> b = m.lastEntry();
        //@ check a == null && b == null;
    }

    public static void sequenced(LinkedHashMap<String,Integer> m) {
        int n = m.sequencedKeySet().size();
        int k = m.sequencedValues().size();
        int l = m.sequencedEntrySet().size();
        int r = m.reversed().size();
        //@ check n == m.size() && k == n && l == n && r == n;
    }
}
