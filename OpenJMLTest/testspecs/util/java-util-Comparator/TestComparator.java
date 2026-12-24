import java.util.Comparator;

// Null arguments to methods whose parameters accept null (#1340)
public class TestComparator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        Comparator<Integer> cmp = (x, y) -> 0;
        nulls(cmp);
        wrong_nulls(cmp);
    }

    public static void nulls(/*@ non_null */ Comparator<Integer> cmp) {
        int r = cmp.compare(null, null);
        //@ check r == cmp.compare(null, null);
    }

    public static void wrong_nulls(/*@ non_null */ Comparator<Integer> cmp) {
        int r = cmp.compare(null, null);
        //@ check !(r == cmp.compare(null, null));
    }
}
