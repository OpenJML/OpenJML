// Shifts (#1139): java and safe math mask the shift distance and wrap the result, as Java does; safe math
// also reports a shift whose Java value differs from the mathematical one; a \bigint lhs neither masks nor wraps
public class A {

    //@ requires k == 1 && m == -1 && h == 0x4000_0000 && kl == 1;
    //@ code_java_math
    public static void java(int k, int m, int h, long kl) {
        int a1 = 1 << 31;
        //@ check a1 == Integer.MIN_VALUE;
        int a2 = k << 31;
        //@ check a2 == Integer.MIN_VALUE;
        int a3 = h << 1;
        //@ check a3 == Integer.MIN_VALUE;
        int a4 = 1 << 33;
        //@ check a4 == 2;
        int a5 = k << 33;
        //@ check a5 == 2;
        int a6 = k << -1;
        //@ check a6 == Integer.MIN_VALUE;
        long b1 = kl << 63;
        //@ check b1 == Long.MIN_VALUE;
        long b2 = kl << 65;
        //@ check b2 == 2;
        int c1 = m >>> 28;
        //@ check c1 == 15;
        int c2 = m >>> 0;
        //@ check c2 == -1;
        int c3 = m >>> 32;
        //@ check c3 == -1;
        long c4 = (long)m >>> 60;
        //@ check c4 == 15;
        long c5 = (long)m >>> 63;
        //@ check c5 == 1;
        int d1 = (7 * m) >> 1;
        //@ check d1 == -4;
    }

    //@ requires k == 1 && m == -1 && h == 0x4000_0000 && kl == 1;
    //@ code_safe_math
    public static void safe(int k, int m, int h, long kl) {
        int s1 = k << 30;
        //@ check s1 == 0x4000_0000;
        int s2 = m << 31; // -2^31 fits
        //@ check s2 == Integer.MIN_VALUE;
        int s3 = k << 31; // reported
        //@ check s3 == Integer.MIN_VALUE;
        int s4 = h << 1; // reported
        //@ check s4 == Integer.MIN_VALUE;
        long s5 = kl << 63; // reported
        //@ check s5 == Long.MIN_VALUE;
        int s6 = m >> 3;
        //@ check s6 == -1;
        int s7 = m >>> 0;
        //@ check s7 == -1;
        int s8 = m >>> 1; // reported
        //@ check s8 == Integer.MAX_VALUE;
        int s9 = k >>> 1;
        //@ check s9 == 0;
    }

    // A compound shift is translated with bit-vectors
    //@ requires k == 1;
    //@ code_safe_math
    public static void compound(int k) {
        int x = k;
        x <<= 31; // reported
        //@ check x == Integer.MIN_VALUE;
    }

    // Safe math reports a shift distance not proved to be in 0..31 (int) or 0..63 (long)
    //@ requires 0 <= k <= 1 && 0 <= n <= 32;
    //@ code_safe_math
    public static void distance(int k, int n) {
        int x = k >> n; // reported: n may be 32
    }

    //@ requires 0 <= k <= 1 && 0 <= n < 32;
    //@ code_safe_math
    public static void distanceOK(int k, long kl, int n) {
        int y = k >> n;
        long z = kl >> n;
    }

    //@ requires k == 1 && m == -1 && h == 0x4000_0000;
    public static void bigint(int k, int m, int h) {
        //@ check ((\bigint)k << 33) == 8589934592L;
        //@ check ((\bigint)h << 2) == 0x1_0000_0000L;
        //@ check ((\bigint)h >> 31) == 0;
        //@ check ((\bigint)m >> 40) == -1;
    }

    //@ requires k == 1 && h == 0x4000_0000;
    //@ spec_java_math
    public static void specJava(int k, int h) {
        //@ check (k << 33) == 2;
        //@ check (h << 1) == Integer.MIN_VALUE;
    }

    public static void main(String... args) {
        java(1, -1, 0x4000_0000, 1L);
        safe(1, -1, 0x4000_0000, 1L);
        compound(1);
        distance(1, 32);
        distanceOK(1, 1L, 31);
        bigint(1, -1, 0x4000_0000);
        specJava(1, 0x4000_0000);
        System.out.println("END");
    }
}
