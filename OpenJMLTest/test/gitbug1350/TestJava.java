// #1350: specs of Arrays.sort, binarySearch, fill and copyOfRange that contradicted Java's behavior.
// Every wrong_ method makes a claim that is false in Java, which must be reported. The other methods must verify.
import java.util.Arrays;

public class TestJava {
    public static void wrong_sortValues() {
        int[] a = {3, 1, 2};
        Arrays.sort(a);
        int x = a[1], y = a[2];
        //@ check x == 3 && y == 3;
    }

    public static void wrong_sortRangeValues() {
        int[] a = {2, 1};
        Arrays.sort(a, 0, 2);
        int x = a[1];
        //@ check x == 1;
    }

    public static void wrong_sortRange() {
        boolean threw = false;
        try { Arrays.sort(new int[2], 0, 3); } catch (ArrayIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_binarySearchEmptyRange() {
        boolean threw = false;
        try { Arrays.binarySearch(new int[2], 3, 3, 5); } catch (ArrayIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_fillEmptyRange() {
        boolean threw = false;
        try { Arrays.fill(new int[2], 3, 3, 1); } catch (ArrayIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_fillRange() {
        boolean threw = false;
        try { Arrays.fill(new int[2], 0, 3, 1); } catch (ArrayIndexOutOfBoundsException e) { threw = true; }
        //@ check !threw;
    }

    public static void wrong_copyOfRangeChar() {
        Arrays.copyOfRange(new char[2], 3, 4); // Precondition
    }

    public static void wrong_copyOfRangeObject() {
        Arrays.copyOfRange(new String[]{"a", "b"}, 3, 4); // Precondition
    }

    // The empty and non-empty cases of fill are disjoint
    public static void wrong_fill() {
        int[] a = new int[4];
        Arrays.fill(a, 1, 3, 7);
        int x = a[1];
        //@ check false;
    }

    // The specs are consistent for NaN and -0.0, which == treats differently than compare does

    public static void wrong_sortNaN() {
        double[] a = {Double.NaN};
        Arrays.sort(a);
        //@ check false;
    }

    public static void wrong_sortNaNFloat() {
        float[] a = {Float.NaN};
        Arrays.sort(a);
        //@ check false;
    }

    public static void wrong_binarySearchZero() {
        double[] a = {-0.0};
        int r = Arrays.binarySearch(a, 0.0);
        //@ check false;
    }

    public static void wrong_binarySearchZeroFloat() {
        float[] a = {-0.0f};
        int r = Arrays.binarySearch(a, 0.0f);
        //@ check false;
    }

    public static void wrong_binarySearchNaN() {
        double[] a = {Double.NaN};
        int r = Arrays.binarySearch(a, Double.NaN);
        //@ check r < 0;
    }

    public static void sorted() {
        int[] a = {3, 1, 2};
        Arrays.sort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void sortedRange() {
        int[] a = {3, 2, 1, 0};
        Arrays.sort(a, 1, 3);
        //@ check a[0] == 3 && a[1] <= a[2] && a[3] == 0;
    }

    public static void inRange() {
        int[] a = new int[4];
        Arrays.fill(a, 1, 3, 7);
        Arrays.fill(a, 4, 4, 9);
        //@ check a[0] == 0 && a[1] == 7 && a[2] == 7 && a[3] == 0;
        int r = Arrays.binarySearch(a, 4, 4, 5);
        //@ check r == -5;
        char[] c = Arrays.copyOfRange(new char[]{'a', 'b'}, 1, 3);
        //@ check c.length == 2 && c[0] == 'b';
    }

    // Elements must be Comparable; String is a Comparable<String>, not a Comparable<Object>

    public static void sortStrings() {
        String[] a = {"b", "a"};
        Arrays.sort(a);
    }

    public static void sortStringsRange() {
        String[] a = {"b", "a"};
        Arrays.sort(a, 0, 2);
    }

    public static void sortStringsNaturalOrder() {
        String[] a = {"b", "a"};
        Arrays.sort(a, null);
    }

    public static void sortStringsRangeNaturalOrder() {
        String[] a = {"b", "a"};
        Arrays.sort(a, 0, 2, null);
    }

    public static void wrong_sortStrings() {
        String[] a = {"b", "a"};
        Arrays.sort(a);
        //@ check false;
    }

    public static void wrong_sortNotComparable() {
        Object[] a = {new Object(), new Object()};
        Arrays.sort(a); // Precondition
    }

    // The not-found case of binarySearch is well-defined

    public static void binarySearchNotFound() {
        int r = Arrays.binarySearch(new long[]{1, 3}, 2L);
        //@ check r == -2;
        r = Arrays.binarySearch(new short[]{1, 3}, (short)2);
        //@ check r == -2;
        r = Arrays.binarySearch(new char[]{'a', 'c'}, 'b');
        //@ check r == -2;
        r = Arrays.binarySearch(new byte[]{1, 3}, (byte)2);
        //@ check r == -2;
    }

    public static void wrong_binarySearchNotFound() {
        int r = Arrays.binarySearch(new long[]{1, 3}, 2L);
        //@ check false;
    }
}
