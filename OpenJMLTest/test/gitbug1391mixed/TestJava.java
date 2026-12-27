// --esc-bv=mixed: only the values joined to a bitwise operation with no exact Int form are bit-vectors (#1391)
import java.time.LocalDate;

public class TestJava {
    public int f;

    public void swap(int a, int b) {
        int x = a, y = b;
        x ^= y; y ^= x; x ^= y;
        //@ check x == b && y == a;
    }

    //@ requires x >= 0 && y >= 0;
    public void andLe(int x, int y) {
        int z = x & y;
        //@ check z <= x && z <= y && z >= 0;
        //@ check z == x; // ERROR
    }

    // a field holding a bit-vector value
    //@ assignable f;
    public void field(int x, int y) {
        f = x | y;
        //@ check (f & x) == x;
        //@ check f == x; // ERROR
    }

    // array elements in a bit-vector group; the index and the length stay Int
    //@ requires a != null && a.length == 4;
    //@ assignable a[0];
    public void array(int[] a, int k) {
        a[0] = a[1] ^ a[2];
        //@ check (a[0] ^ a[2]) == a[1];
        //@ check a[0] == k; // ERROR
    }

    // a bit-vector value used as an array index
    //@ requires a != null && a.length == 16;
    public int index(int[] a, int x, int y) {
        int i = (x ^ y) & 15;
        //@ check 0 <= i && i < 16;
        return a[i];
    }

    // LocalDate.hashCode's spec has bit operations; equals with a String literal uses the Strings theory (#1388)
    public void localDate(LocalDate d) {
        //@ assume d != null;
        boolean b = d.equals("2024-05-10");
        //@ check !b;
    }

    // The adder's conditional for -i carries the constant type of its literal branch: not a constant (#1391)
    //@ ensures \result == (i>0? 1: i == 0? 0: -1);
    public static int signum(int i) {
        return (i >> 31) | (-i >>> 31); // ERROR (int negation)
    }

    // Wrapping multiplication of a bit-vector value is bvmul, not Int multiplication between conversions (#1391)
    //@ ensures \result == (((s ^ t) * 0x5DEECE66DL + 0xBL) & ((1L << 48) - 1));
    /*@ code_java_math spec_java_math */ public static long lcg(long s, long t) {
        return ((s ^ t) * 0x5DEECE66DL + 0xBL) & ((1L << 48) - 1);
    }

    /*@ code_java_math spec_java_math */ public static void lcgSame(long s, long t) {
        long a = lcg(s, t);
        long b = lcg(s, t);
        //@ check a == b;
        //@ check 0 <= a < (1L << 48);
    }

    // Safe math: the range check of a bit-vector product is exact
    public static long mulChecked(long s, long t) {
        return (s ^ t) * 3; // ERROR (long multiply)
    }

    public static long mulCheckedOK(long s, long t) {
        return ((s ^ t) & 0xFFFF) * 3; // OK
    }
}
