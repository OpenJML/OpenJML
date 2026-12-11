@org.jmlspecs.annotation.NullableByDefault
public class TestLong {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10L, -42L);
        wrong_esc(10L, -42L);
        escCounts(0x1234_5678_9abc_def0L);
        wrong_escCounts(0x1234_5678_9abc_def0L);
        escBits(0x1234_5678_9abc_def0L);
        wrong_escBits(0x1234_5678_9abc_def0L);
        compare();
        wrong_compare();
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void esc(long x, long y) {
        //@ check Long.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1);
        //@ check Long.compareUnsigned(-1L, 1L) == 1;
        //@ check Long.compareUnsigned(1L, -1L) == -1;
        //@ check Long.compareUnsigned(x, x) == 0;
        long s = x + y;
        //@ check Long.sum(x, y) == s;
        //@ check Long.max(x, y) == (x > y ? x : y);
        //@ check Long.min(x, y) == (x < y ? x : y);
        //@ check Long.signum(x) == (x > 0 ? 1 : x == 0 ? 0 : -1);
        //@ check Long.signum(Long.MIN_VALUE) == -1;
    }

    // Stated arithmetically: no bit-vector reasoning needed
    public static void escCounts(long i) {
        //@ check Long.bitCount(0L) == 0;
        //@ check Long.bitCount(-1L) == 64;
        //@ check 0 <= Long.bitCount(i) <= 64;
        //@ check Long.highestOneBit(0L) == 0L;
        //@ check Long.highestOneBit(-5L) == Long.MIN_VALUE;
        //@ check Long.highestOneBit(12L) == 8L;
        //@ check Long.lowestOneBit(12L) == 4L;
        //@ check Long.numberOfLeadingZeros(0L) == 64;
        //@ check Long.numberOfLeadingZeros(1L) == 63;
        //@ check Long.numberOfLeadingZeros(-1L) == 0;
        //@ check Long.numberOfTrailingZeros(0L) == 64;
        //@ check Long.numberOfTrailingZeros(8L) == 3;
    }

    // Bit-level specs: the proof of this method uses bit-vector arithmetic
    @org.jmlspecs.annotation.CodeJavaMath
    public static void escBits(long i) {
        //@ check Long.hashCode(5L) == 5;
        //@ check Long.hashCode(-1L) == 0;
        //@ check Long.hashCode(1L << 32) == 1;
        //@ check Long.rotateLeft(i, 64) == i;
        //@ check Long.rotateRight(1L, 1) == Long.MIN_VALUE;
        //@ check Long.rotateRight(Long.rotateLeft(i, 9), 9) == i;
        //@ check Long.reverseBytes(0x0102_0304_0506_0708L) == 0x0807_0605_0403_0201L;
        //@ check Long.reverse(1L) == Long.MIN_VALUE;
    }

    public static void compare() {
        //@ check Long.compare(3L, 5L) == -1 && Long.compare(5L, 5L) == 0 && Long.compare(5L, 3L) == 1;
        //@ check Long.compare(Long.MIN_VALUE, Long.MAX_VALUE) == -1 && Long.compare(-1L, Long.MIN_VALUE) == 1;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc(long x, long y) {
        //@ check !(Long.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1));
        //@ check !(Long.compareUnsigned(-1L, 1L) == 1);
        //@ check !(Long.compareUnsigned(1L, -1L) == -1);
        //@ check !(Long.compareUnsigned(x, x) == 0);
        long s = x + y;
        //@ check !(Long.sum(x, y) == s);
        //@ check !(Long.max(x, y) == (x > y ? x : y));
        //@ check !(Long.min(x, y) == (x < y ? x : y));
        //@ check !(Long.signum(x) == (x > 0 ? 1 : x == 0 ? 0 : -1));
        //@ check Long.signum(Long.MIN_VALUE) != -1;
    }

    public static void wrong_escCounts(long i) {
        //@ check Long.bitCount(0L) != 0;
        //@ check !(Long.bitCount(-1L) == 64);
        //@ check !(0 <= Long.bitCount(i) <= 64);
        //@ check Long.highestOneBit(0L) != 0L;
        //@ check !(Long.highestOneBit(-5L) == Long.MIN_VALUE);
        //@ check Long.highestOneBit(12L) != 8L;
        //@ check Long.lowestOneBit(12L) != 4L;
        //@ check Long.numberOfLeadingZeros(0L) != 64;
        //@ check Long.numberOfLeadingZeros(1L) != 63;
        //@ check !(Long.numberOfLeadingZeros(-1L) == 0);
        //@ check Long.numberOfTrailingZeros(0L) != 64;
        //@ check Long.numberOfTrailingZeros(8L) != 3;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits(long i) {
        //@ check Long.hashCode(5L) != 5;
        //@ check !(Long.hashCode(-1L) == 0);
        //@ check !(Long.hashCode(1L << 32) == 1);
        //@ check !(Long.rotateLeft(i, 64) == i);
        //@ check !(Long.rotateRight(1L, 1) == Long.MIN_VALUE);
        //@ check !(Long.rotateRight(Long.rotateLeft(i, 9), 9) == i);
        //@ check Long.reverseBytes(0x0102_0304_0506_0708L) != 0x0807_0605_0403_0201L;
        //@ check Long.reverse(1L) != Long.MIN_VALUE;
    }

    public static void wrong_compare() {
        //@ check !(Long.compare(3L, 5L) == -1 && Long.compare(5L, 5L) == 0 && Long.compare(5L, 3L) == 1);
        //@ check !(Long.compare(Long.MIN_VALUE, Long.MAX_VALUE) == -1 && Long.compare(-1L, Long.MIN_VALUE) == 1);
    }
}
