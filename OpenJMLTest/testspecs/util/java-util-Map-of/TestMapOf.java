import java.util.*;

public class TestMapOf {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        of0();
        of1("a", 1);
        of2("a", 1, "b", 2);
        ofNull(null);
        ofDuplicate("a");
        of10(new Integer[]{0, 1, 2, 3, 4, 5, 6, 7, 8, 9});
        entry("a", 1);
        ofEntries("a", 1);
        copyOf("a", 1);
        System.out.println("DONE");
    }

    public static void of0() {
        Map<String,Integer> m = Map.of();
        boolean b = m.isEmpty();
        //@ check b;
    }

    public static void of1(String k, Integer v) {
        Map<String,Integer> m = Map.of(k, v);
        /*@ nullable */ Integer x = m.get(k);
        int n = m.size();
        //@ check x == v && n == 1;
    }

    public static void of2(String k, Integer v, String l, Integer w) {
        //-RAC@ assume k.uniqueHash() != l.uniqueHash();
        Map<String,Integer> m = Map.of(k, v, l, w);
        /*@ nullable */ Integer x = m.get(l);
        int n = m.size();
        //@ check x == w && n == 2;
    }

    public static void ofNull(/*@ nullable */ String k) {
        //@ assume k == null;
        try {
            Map.of(k, 1);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofDuplicate(String k) {
        try {
            Map.of(k, 1, k, 2);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void of10(Integer[] k) {
        //@ assume k.length == 10 && \nonnullelements(k);
        // Assumed: ESC does not know that the hashes of distinct boxed integers differ (#1143)
        //-RAC@ assume (\forall int i, j; 0 <= i < j < 10; k[i].uniqueHash() != k[j].uniqueHash());
        Map<Integer,Integer> m = Map.of(k[0], 0, k[1], 1, k[2], 2, k[3], 3, k[4], 4, k[5], 5, k[6], 6, k[7], 7, k[8], 8, k[9], 9);
        int n = m.size();
        /*@ nullable */ Integer x = m.get(k[9]);
        //@ check n == 10 && x == 9;
    }

    public static void entry(String k, Integer v) {
        Map.Entry<String,Integer> e = Map.entry(k, v);
        String x = e.getKey();
        Integer y = e.getValue();
        //@ check x == k && y == v;
    }

    public static void ofEntries(String k, Integer v) {
        Map<String,Integer> m = Map.ofEntries(Map.entry(k, v));
        int n = m.size();
        //@ check n == 1;
    }

    public static void copyOf(String k, Integer v) {
        Map<String,Integer> m = Map.copyOf(Map.of(k, v));
        /*@ nullable */ Integer x = m.get(k);
        //@ check x == v;
    }
}
