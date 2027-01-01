import java.util.Comparator;
import java.util.*;
import java.util.function.*;

// Null arguments to methods whose parameters accept null (#1340)
public class TestComparator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        Comparator<Integer> cmp = (x, y) -> 0;
        nulls(cmp);
        wrong_nulls(cmp);
        makers();
        comparingNull(null);
        comparingIntNull(null);
        thenNull(Comparator.naturalOrder(), null);
    }

    public static void nulls(/*@ non_null */ Comparator<Integer> cmp) {
        int r = cmp.compare(null, null);
        //@ check r == cmp.compare(null, null);
    }

    public static void wrong_nulls(/*@ non_null */ Comparator<Integer> cmp) {
        int r = cmp.compare(null, null);
        //@ check !(r == cmp.compare(null, null));
    }

    public static void makers() {
        Comparator<String> a = Comparator.naturalOrder();
        Comparator<String> b = Comparator.reverseOrder();
        Comparator<String> c = Comparator.nullsFirst(a);
        Comparator<String> d = Comparator.nullsLast(null);
        Comparator<String> e = a.reversed();
        Comparator<String> f = a.thenComparing(b);
        //@ check a != null && b != null && c != null && d != null && e != null && f != null;
    }

    public static void comparingNull(/*@ nullable */ Function<String, String> f) {
        //@ assume f == null;
        try {
            Comparator.comparing(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void comparingIntNull(/*@ nullable */ ToIntFunction<String> f) {
        //@ assume f == null;
        try {
            Comparator.comparingInt(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void thenNull(Comparator<String> c, /*@ nullable */ Comparator<String> d) {
        //@ assume d == null;
        try {
            c.thenComparing(d);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
