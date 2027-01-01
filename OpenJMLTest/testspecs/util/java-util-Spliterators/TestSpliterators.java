import java.util.*;

public class TestSpliterators {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empties();
        ofObjects(new Object[]{"a", "b"});
        ofObjectRange(new Object[]{"a", "b"}, 1, 2);
        badObjectRange(new Object[]{"a", "b"}, -1);
        nullObjects(null);
        ofInts(new int[]{1, 2});
        ofIntRange(new int[]{1, 2}, 1, 2);
        badIntRange(new int[]{1, 2}, -1);
        nullInts(null);
        ofLongs(new long[]{1, 2});
        ofLongRange(new long[]{1, 2}, 1, 2);
        badLongRange(new long[]{1, 2}, -1);
        nullLongs(null);
        ofDoubles(new double[]{1, 2});
        ofDoubleRange(new double[]{1, 2}, 1, 2);
        badDoubleRange(new double[]{1, 2}, -1);
        nullDoubles(null);
        ofIterator(List.of("a").iterator(), 1);
        nullIterator(null);
        nullSpliterator(null);
        nullCollection(null);
        toIterator(List.of("a").spliterator());
        System.out.println("DONE");
    }

    public static void empties() {
        long a = Spliterators.emptySpliterator().estimateSize();
        long b = Spliterators.emptyIntSpliterator().estimateSize();
        long c = Spliterators.emptyLongSpliterator().estimateSize();
        long d = Spliterators.emptyDoubleSpliterator().estimateSize();
        //@ check a == 0 && b == 0 && c == 0 && d == 0;
    }

    public static void ofObjects(Object[] a) {
        long n = Spliterators.spliterator(a, 0).estimateSize();
        //@ check n == a.length;
    }

    public static void ofObjectRange(Object[] a, int i, int j) {
        //@ assume 0 <= i <= j <= a.length;
        long n = Spliterators.spliterator(a, i, j, 0).estimateSize();
        //@ check n == j - i;
    }

    public static void badObjectRange(Object[] a, int i) {
        //@ assume i < 0;
        try {
            Spliterators.spliterator(a, i, a.length, 0);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullObjects(Object /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Spliterators.spliterator(a, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofInts(int[] a) {
        long n = Spliterators.spliterator(a, 0).estimateSize();
        //@ check n == a.length;
    }

    public static void ofIntRange(int[] a, int i, int j) {
        //@ assume 0 <= i <= j <= a.length;
        long n = Spliterators.spliterator(a, i, j, 0).estimateSize();
        //@ check n == j - i;
    }

    public static void badIntRange(int[] a, int i) {
        //@ assume i < 0;
        try {
            Spliterators.spliterator(a, i, a.length, 0);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullInts(int /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Spliterators.spliterator(a, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofLongs(long[] a) {
        long n = Spliterators.spliterator(a, 0).estimateSize();
        //@ check n == a.length;
    }

    public static void ofLongRange(long[] a, int i, int j) {
        //@ assume 0 <= i <= j <= a.length;
        long n = Spliterators.spliterator(a, i, j, 0).estimateSize();
        //@ check n == j - i;
    }

    public static void badLongRange(long[] a, int i) {
        //@ assume i < 0;
        try {
            Spliterators.spliterator(a, i, a.length, 0);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullLongs(long /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Spliterators.spliterator(a, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofDoubles(double[] a) {
        long n = Spliterators.spliterator(a, 0).estimateSize();
        //@ check n == a.length;
    }

    public static void ofDoubleRange(double[] a, int i, int j) {
        //@ assume 0 <= i <= j <= a.length;
        long n = Spliterators.spliterator(a, i, j, 0).estimateSize();
        //@ check n == j - i;
    }

    public static void badDoubleRange(double[] a, int i) {
        //@ assume i < 0;
        try {
            Spliterators.spliterator(a, i, a.length, 0);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void nullDoubles(double /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Spliterators.spliterator(a, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofIterator(Iterator<String> i, long n) {
        //@ assume n >= 0;
        long m = Spliterators.spliterator(i, n, 0).estimateSize();
        long k = Spliterators.spliteratorUnknownSize(i, 0).estimateSize();
        //@ check m == n && k == Long.MAX_VALUE;
    }

    public static void nullIterator(/*@ nullable */ Iterator<String> i) {
        //@ assume i == null;
        try {
            Spliterators.spliteratorUnknownSize(i, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullSpliterator(/*@ nullable */ Spliterator<String> i) {
        //@ assume i == null;
        try {
            Spliterators.iterator(i);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullCollection(/*@ nullable */ Collection<String> i) {
        //@ assume i == null;
        try {
            Spliterators.spliterator(i, 0);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void toIterator(Spliterator<String> s) {
        Iterator<String> i = Spliterators.iterator(s);
        //@ check i != null;
    }
}
