import java.util.List;

// A .jml method whose result type uses the method's own type parameters matches the source class (#1136)
public class G {
    public static <T> T id(T x) { return x; }
    public static <T> List<T> wrap(List<T> x) { return x; }
    public static <T> T[] arr(T[] a) { return a; }
    public static <T extends Comparable<T>> T max(T a, T b) { return a; }
    public static <T> T ren(T x) { return x; }

    // Clients see the specs
    public static void client(String s, Integer[] a) {
        String r = ren(s);
        //@ assert r == s;
        Integer[] b = arr(a);
        //@ assert b == a;
        String m = max(s, "x");
        //@ assert m == s;
    }
}
