// GB.class is compiled from:
//   public class GB<E> {
//       public static <T> T id(T x) { return x; }
//       public static <T> List<T> wrap(List<T> x) { return x; }
//       public static <T> T[] arr(T[] a) { return a; }
//       public static <T extends Comparable<T>> T max(T a, T b) { return a; }
//       public <T> E cls(T x) { return null; }
//   }
// Only the class file is on the classpath; specs/GB.jml result types use the methods' own type parameters (#1136)
public class C {
    public void m(String s, Integer[] a, GB<String> g) {
        String r = GB.id(s);
        //@ assert r == s;
        Integer[] b = GB.arr(a);
        //@ assert b == a;
        String x = GB.max(s, "x");
        //@ assert x == s;
        /*@ nullable */ String c = g.cls(s);
        //@ assert c == null;
    }
}
