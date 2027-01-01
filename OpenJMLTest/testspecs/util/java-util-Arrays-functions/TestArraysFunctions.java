import java.util.*;
import java.util.function.*;

public class TestArraysFunctions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setAllNullInt(new int[]{1, 2, 3}, null);
        prefixNullInt(new int[]{1, 2, 3}, null);
        splitInt(new int[]{1, 2, 3});
        badSplitInt(new int[]{1, 2, 3});
        streamsInt(new int[]{1, 2, 3});
        badStreamInt(new int[]{1, 2, 3});
        setAllNullLong(new long[]{1, 2, 3}, null);
        prefixNullLong(new long[]{1, 2, 3}, null);
        splitLong(new long[]{1, 2, 3});
        badSplitLong(new long[]{1, 2, 3});
        streamsLong(new long[]{1, 2, 3});
        badStreamLong(new long[]{1, 2, 3});
        setAllNullDouble(new double[]{1, 2, 3}, null);
        prefixNullDouble(new double[]{1, 2, 3}, null);
        splitDouble(new double[]{1, 2, 3});
        badSplitDouble(new double[]{1, 2, 3});
        streamsDouble(new double[]{1, 2, 3});
        badStreamDouble(new double[]{1, 2, 3});
        splitObjects(new String[]{"a", "b"});
        setAllNull(new String[]{"a", "b"}, null);
        searchObjects(new String[]{"a", "b"}, "b");
        sortObjects(new String[]{"a", "b"});
        equalsNullComparator(new String[]{"a", "b"}, null);
        compareNullComparator(new String[]{"a", "b"}, null);
        System.out.println("DONE");
    }

    public static void setAllNullInt(int[] a, /*@ nullable */ IntUnaryOperator g) {
        //@ assume g == null;
        try {
            Arrays.setAll(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void prefixNullInt(int[] a, /*@ nullable */ IntBinaryOperator g) {
        //@ assume g == null;
        try {
            Arrays.parallelPrefix(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void splitInt(int[] a) {
        //@ assume a.length == 3;
        long n = Arrays.spliterator(a).estimateSize();
        long m = Arrays.spliterator(a, 1, 3).estimateSize();
        //@ check n == 3 && m == 2;
    }

    public static void badSplitInt(int[] a) {
        try {
            Arrays.spliterator(a, 2, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void streamsInt(int[] a) {
        Object s = Arrays.stream(a);
        Object r = Arrays.stream(a, 0, a.length);
        //@ check s != null && r != null;
    }

    public static void badStreamInt(int[] a) {
        try {
            Arrays.stream(a, -1, a.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void setAllNullLong(long[] a, /*@ nullable */ IntToLongFunction g) {
        //@ assume g == null;
        try {
            Arrays.setAll(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void prefixNullLong(long[] a, /*@ nullable */ LongBinaryOperator g) {
        //@ assume g == null;
        try {
            Arrays.parallelPrefix(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void splitLong(long[] a) {
        //@ assume a.length == 3;
        long n = Arrays.spliterator(a).estimateSize();
        long m = Arrays.spliterator(a, 1, 3).estimateSize();
        //@ check n == 3 && m == 2;
    }

    public static void badSplitLong(long[] a) {
        try {
            Arrays.spliterator(a, 2, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void streamsLong(long[] a) {
        Object s = Arrays.stream(a);
        Object r = Arrays.stream(a, 0, a.length);
        //@ check s != null && r != null;
    }

    public static void badStreamLong(long[] a) {
        try {
            Arrays.stream(a, -1, a.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void setAllNullDouble(double[] a, /*@ nullable */ IntToDoubleFunction g) {
        //@ assume g == null;
        try {
            Arrays.setAll(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void prefixNullDouble(double[] a, /*@ nullable */ DoubleBinaryOperator g) {
        //@ assume g == null;
        try {
            Arrays.parallelPrefix(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void splitDouble(double[] a) {
        //@ assume a.length == 3;
        long n = Arrays.spliterator(a).estimateSize();
        long m = Arrays.spliterator(a, 1, 3).estimateSize();
        //@ check n == 3 && m == 2;
    }

    public static void badSplitDouble(double[] a) {
        try {
            Arrays.spliterator(a, 2, 1);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void streamsDouble(double[] a) {
        Object s = Arrays.stream(a);
        Object r = Arrays.stream(a, 0, a.length);
        //@ check s != null && r != null;
    }

    public static void badStreamDouble(double[] a) {
        try {
            Arrays.stream(a, -1, a.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void splitObjects(String[] a) {
        //@ assume a.length == 2;
        long n = Arrays.spliterator(a).estimateSize();
        long m = Arrays.spliterator(a, 1, 1).estimateSize();
        //@ check n == 2 && m == 0;
    }

    public static void setAllNull(String[] a, /*@ nullable */ IntFunction<String> g) {
        //@ assume g == null;
        try {
            Arrays.setAll(a, g);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void searchObjects(String[] a, String k) {
        try {
            int i = Arrays.binarySearch(a, 0, a.length, k);
            //@ check i < a.length;
        } catch (RuntimeException e) {
        }
    }

    public static void sortObjects(String[] a) {
        int n = a.length;
        try {
            Arrays.parallelSort(a);
            //@ check a.length == n;
        } catch (RuntimeException e) {
        }
    }

    public static void equalsNullComparator(String[] a, /*@ nullable */ Comparator<String> c) {
        //@ assume c == null;
        try {
            Arrays.equals(a, a, c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void compareNullComparator(String[] a, /*@ nullable */ Comparator<String> c) {
        //@ assume c == null;
        try {
            Arrays.compare(a, a, c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
