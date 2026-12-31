import java.util.*;

public class TestArraysRanges {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        searchByte(new byte[]{1, 2, 3}, (byte)2);
        missingByte(new byte[]{1, 2, 3}, (byte)9);
        badSearchByte(new byte[]{1, 2, 3});
        parallelSortByte(new byte[]{3, 1, 2});
        searchShort(new short[]{1, 2, 3}, (short)2);
        missingShort(new short[]{1, 2, 3}, (short)9);
        badSearchShort(new short[]{1, 2, 3});
        parallelSortShort(new short[]{3, 1, 2});
        searchChar(new char[]{1, 2, 3}, (char)2);
        missingChar(new char[]{1, 2, 3}, (char)9);
        badSearchChar(new char[]{1, 2, 3});
        parallelSortChar(new char[]{3, 1, 2});
        searchInt(new int[]{1, 2, 3}, 2);
        missingInt(new int[]{1, 2, 3}, 9);
        badSearchInt(new int[]{1, 2, 3});
        parallelSortInt(new int[]{3, 1, 2});
        searchLong(new long[]{1, 2, 3}, 2);
        missingLong(new long[]{1, 2, 3}, 9);
        badSearchLong(new long[]{1, 2, 3});
        parallelSortLong(new long[]{3, 1, 2});
        searchFloat(new float[]{1, 2, 3}, 2);
        badSearchFloat(new float[]{1, 2, 3});
        parallelSortFloat(new float[]{3, 1, 2});
        searchDouble(new double[]{1, 2, 3}, 2);
        badSearchDouble(new double[]{1, 2, 3});
        parallelSortDouble(new double[]{3, 1, 2});
        equalRangesByte(new byte[]{1, 2, 3}, new byte[]{2, 3, 4});
        mismatchByte(new byte[]{1, 2, 3}, new byte[]{1, 2, 4});
        sameByte(new byte[]{1, 2, 3});
        badRangeByte(new byte[]{1, 2, 3}, new byte[]{2, 3, 4});
        mismatchNullByte(new byte[]{1, 2, 3}, null);
        equalRangesShort(new short[]{1, 2, 3}, new short[]{2, 3, 4});
        mismatchShort(new short[]{1, 2, 3}, new short[]{1, 2, 4});
        sameShort(new short[]{1, 2, 3});
        badRangeShort(new short[]{1, 2, 3}, new short[]{2, 3, 4});
        mismatchNullShort(new short[]{1, 2, 3}, null);
        equalRangesChar(new char[]{1, 2, 3}, new char[]{2, 3, 4});
        mismatchChar(new char[]{1, 2, 3}, new char[]{1, 2, 4});
        sameChar(new char[]{1, 2, 3});
        badRangeChar(new char[]{1, 2, 3}, new char[]{2, 3, 4});
        mismatchNullChar(new char[]{1, 2, 3}, null);
        equalRangesInt(new int[]{1, 2, 3}, new int[]{2, 3, 4});
        mismatchInt(new int[]{1, 2, 3}, new int[]{1, 2, 4});
        sameInt(new int[]{1, 2, 3});
        badRangeInt(new int[]{1, 2, 3}, new int[]{2, 3, 4});
        mismatchNullInt(new int[]{1, 2, 3}, null);
        equalRangesLong(new long[]{1, 2, 3}, new long[]{2, 3, 4});
        mismatchLong(new long[]{1, 2, 3}, new long[]{1, 2, 4});
        sameLong(new long[]{1, 2, 3});
        badRangeLong(new long[]{1, 2, 3}, new long[]{2, 3, 4});
        mismatchNullLong(new long[]{1, 2, 3}, null);
        equalRangesFloat(new float[]{1, 2, 3}, new float[]{2, 3, 4});
        mismatchFloat();
        sameFloat(new float[]{1, 2, 3});
        badRangeFloat(new float[]{1, 2, 3}, new float[]{2, 3, 4});
        mismatchNullFloat(new float[]{1, 2, 3}, null);
        equalRangesDouble(new double[]{1, 2, 3}, new double[]{2, 3, 4});
        mismatchDouble();
        sameDouble(new double[]{1, 2, 3});
        badRangeDouble(new double[]{1, 2, 3}, new double[]{2, 3, 4});
        mismatchNullDouble(new double[]{1, 2, 3}, null);
        equalRangesBoolean(new boolean[]{true, false, false}, new boolean[]{false, false, true});
        mismatchBoolean(new boolean[]{true, false, false}, new boolean[]{true, false, true});
        sameBoolean(new boolean[]{true, false, false});
        badRangeBoolean(new boolean[]{true, false, false}, new boolean[]{false, false, true});
        mismatchNullBoolean(new boolean[]{true, false, false}, null);
        unsignedByte();
        unsignedShort();
        unsignedInt();
        unsignedLong();
        System.out.println("DONE");
    }

    public static void searchByte(byte[] a, byte k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void missingByte(byte[] a, byte k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == -4;
    }

    public static void badSearchByte(byte[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, (byte)1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortByte(byte[] a) {
        //@ assume a.length == 3;
        Arrays.parallelSort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void searchShort(short[] a, short k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void missingShort(short[] a, short k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == -4;
    }

    public static void badSearchShort(short[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, (short)1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortShort(short[] a) {
        //@ assume a.length == 3;
        Arrays.parallelSort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void searchChar(char[] a, char k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void missingChar(char[] a, char k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == -4;
    }

    public static void badSearchChar(char[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, (char)1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortChar(char[] a) {
        //@ assume a.length == 3;
        Arrays.parallelSort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void searchInt(int[] a, int k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void missingInt(int[] a, int k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == -4;
    }

    public static void badSearchInt(int[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortInt(int[] a) {
        //@ assume a.length == 3;
        Arrays.parallelSort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void searchLong(long[] a, long k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void missingLong(long[] a, long k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == -4;
    }

    public static void badSearchLong(long[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortLong(long[] a) {
        //@ assume a.length == 3;
        Arrays.parallelSort(a);
        //@ check a[0] <= a[1] && a[1] <= a[2];
    }

    public static void searchFloat(float[] a, float k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void badSearchFloat(float[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortFloat(float[] a) {
        int n = a.length;
        Arrays.parallelSort(a);
        //@ check a.length == n;
    }

    public static void searchDouble(double[] a, double k) {
        //@ assume a.length == 3 && a[0] < a[1] && a[1] < a[2] && a[2] < 100 && a[1] == k && k > 0;
        int i = Arrays.binarySearch(a, 0, 3, k);
        //@ check i == 1;
    }

    public static void badSearchDouble(double[] a) {
        try {
            Arrays.binarySearch(a, 2, 1, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void parallelSortDouble(double[] a) {
        int n = a.length;
        Arrays.parallelSort(a);
        //@ check a.length == n;
    }

    public static void equalRangesByte(byte[] a, byte[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchByte(byte[] a, byte[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && a[2] < b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameByte(byte[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeByte(byte[] a, byte[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullByte(byte[] a, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesShort(short[] a, short[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchShort(short[] a, short[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && a[2] < b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameShort(short[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeShort(short[] a, short[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullShort(short[] a, short /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesChar(char[] a, char[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchChar(char[] a, char[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && a[2] < b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameChar(char[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeChar(char[] a, char[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullChar(char[] a, char /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesInt(int[] a, int[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchInt(int[] a, int[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && a[2] < b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameInt(int[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeInt(int[] a, int[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullInt(int[] a, int /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesLong(long[] a, long[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchLong(long[] a, long[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && a[2] < b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameLong(long[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeLong(long[] a, long[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullLong(long[] a, long /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesFloat(float[] a, float[] b) {
        //@ assume a.length == 3 && b.length == 3;
        boolean r = Arrays.equals(a, 1, 3, b, 0, 1);
        boolean s = Arrays.equals(a, 1, 1, b, 2, 2);
        //@ check !r && s;
    }

    public static void mismatchFloat() {
        float[] a = {1, 2, 3};
        float[] b = {1, 2, 4};
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        //@ check i == 2 && c < 0;
    }

    public static void sameFloat(float[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeFloat(float[] a, float[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullFloat(float[] a, float /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesDouble(double[] a, double[] b) {
        //@ assume a.length == 3 && b.length == 3;
        boolean r = Arrays.equals(a, 1, 3, b, 0, 1);
        boolean s = Arrays.equals(a, 1, 1, b, 2, 2);
        //@ check !r && s;
    }

    public static void mismatchDouble() {
        double[] a = {1, 2, 3};
        double[] b = {1, 2, 4};
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        //@ check i == 2 && c < 0;
    }

    public static void sameDouble(double[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeDouble(double[] a, double[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullDouble(double[] a, double /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void equalRangesBoolean(boolean[] a, boolean[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[1] == b[0] && a[2] == b[1];
        boolean r = Arrays.equals(a, 1, 3, b, 0, 2);
        boolean s = Arrays.equals(a, 1, 3, b, 0, 1);
        //@ check r && !s;
    }

    public static void mismatchBoolean(boolean[] a, boolean[] b) {
        //@ assume a.length == 3 && b.length == 3 && a[0] == b[0] && a[1] == b[1] && !a[2] && b[2];
        int i = Arrays.mismatch(a, b);
        int c = Arrays.compare(a, b);
        int d = Arrays.compare(a, 0, 2, b, 0, 3);
        //@ check i == 2 && c < 0 && d < 0;
    }

    public static void sameBoolean(boolean[] a) {
        int i = Arrays.mismatch(a, a);
        int c = Arrays.compare(a, a);
        int d = Arrays.compare(a, null);
        //@ check i == -1 && c == 0 && d > 0;
    }

    public static void badRangeBoolean(boolean[] a, boolean[] b) {
        try {
            Arrays.equals(a, 0, a.length, b, -1, b.length);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
        }
    }

    public static void mismatchNullBoolean(boolean[] a, boolean /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            Arrays.mismatch(a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void unsignedByte() {
        byte[] a = {1, -1};
        byte[] b = {1, 5};
        int c = Arrays.compareUnsigned(a, b);
        int d = Arrays.compare(a, b);
        //@ check c > 0 && d < 0;
    }

    public static void unsignedShort() {
        short[] a = {1, -1};
        short[] b = {1, 5};
        int c = Arrays.compareUnsigned(a, b);
        int d = Arrays.compare(a, b);
        //@ check c > 0 && d < 0;
    }

    public static void unsignedInt() {
        int[] a = {1, -1};
        int[] b = {1, 5};
        int c = Arrays.compareUnsigned(a, b);
        int d = Arrays.compare(a, b);
        //@ check c > 0 && d < 0;
    }

    public static void unsignedLong() {
        long[] a = {1, -1};
        long[] b = {1, 5};
        int c = Arrays.compareUnsigned(a, b);
        int d = Arrays.compare(a, b);
        //@ check c > 0 && d < 0;
    }
}
