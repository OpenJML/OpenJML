@org.jmlspecs.annotation.NullableByDefault
public class TestLong {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10L, -42L);
        wrong_esc_1(10L, -42L);
        wrong_esc_2(10L, -42L);
        wrong_esc_3(10L, -42L);
        wrong_esc_4(10L, -42L);
        wrong_esc_5(10L, -42L);
        wrong_esc_6(10L, -42L);
        wrong_esc_7(10L, -42L);
        wrong_esc_8(10L, -42L);
        wrong_esc_9(10L, -42L);
        escCounts(0x1234_5678_9abc_def0L);
        wrong_escCounts_1(0x1234_5678_9abc_def0L);
        wrong_escCounts_2(0x1234_5678_9abc_def0L);
        wrong_escCounts_3(0x1234_5678_9abc_def0L);
        wrong_escCounts_4(0x1234_5678_9abc_def0L);
        wrong_escCounts_5(0x1234_5678_9abc_def0L);
        wrong_escCounts_6(0x1234_5678_9abc_def0L);
        wrong_escCounts_7(0x1234_5678_9abc_def0L);
        wrong_escCounts_8(0x1234_5678_9abc_def0L);
        wrong_escCounts_9(0x1234_5678_9abc_def0L);
        wrong_escCounts_10(0x1234_5678_9abc_def0L);
        wrong_escCounts_11(0x1234_5678_9abc_def0L);
        wrong_escCounts_12(0x1234_5678_9abc_def0L);
        escBits(0x1234_5678_9abc_def0L);
        wrong_escBits_1(0x1234_5678_9abc_def0L);
        wrong_escBits_2(0x1234_5678_9abc_def0L);
        wrong_escBits_3(0x1234_5678_9abc_def0L);
        wrong_escBits_4(0x1234_5678_9abc_def0L);
        wrong_escBits_5(0x1234_5678_9abc_def0L);
        wrong_escBits_6(0x1234_5678_9abc_def0L);
        wrong_escBits_7(0x1234_5678_9abc_def0L);
        wrong_escBits_8(0x1234_5678_9abc_def0L);
        compare();
        wrong_compare_1();
        wrong_compare_2();
        narrowing();
        hash();
        signedInt();
        wrong_narrowing_1();
        wrong_narrowing_2();
        wrong_narrowing_3();
        wrong_hash();
        wrong_signedInt();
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
    public static void wrong_esc_1(long x, long y) {
        //@ check !(Long.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_2(long x, long y) {
        //@ check !(Long.compareUnsigned(-1L, 1L) == 1);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_3(long x, long y) {
        //@ check !(Long.compareUnsigned(1L, -1L) == -1);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_4(long x, long y) {
        //@ check !(Long.compareUnsigned(x, x) == 0);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_5(long x, long y) {
        long s = x + y;
        //@ check !(Long.sum(x, y) == s);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_6(long x, long y) {
        //@ check !(Long.max(x, y) == (x > y ? x : y));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_7(long x, long y) {
        //@ check !(Long.min(x, y) == (x < y ? x : y));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_8(long x, long y) {
        //@ check !(Long.signum(x) == (x > 0 ? 1 : x == 0 ? 0 : -1));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_9(long x, long y) {
        //@ check Long.signum(Long.MIN_VALUE) != -1;
    }

    public static void wrong_escCounts_1(long i) {
        //@ check Long.bitCount(0L) != 0;
    }

    public static void wrong_escCounts_2(long i) {
        //@ check !(Long.bitCount(-1L) == 64);
    }

    public static void wrong_escCounts_3(long i) {
        //@ check !(0 <= Long.bitCount(i) <= 64);
    }

    public static void wrong_escCounts_4(long i) {
        //@ check Long.highestOneBit(0L) != 0L;
    }

    public static void wrong_escCounts_5(long i) {
        //@ check !(Long.highestOneBit(-5L) == Long.MIN_VALUE);
    }

    public static void wrong_escCounts_6(long i) {
        //@ check Long.highestOneBit(12L) != 8L;
    }

    public static void wrong_escCounts_7(long i) {
        //@ check Long.lowestOneBit(12L) != 4L;
    }

    public static void wrong_escCounts_8(long i) {
        //@ check Long.numberOfLeadingZeros(0L) != 64;
    }

    public static void wrong_escCounts_9(long i) {
        //@ check Long.numberOfLeadingZeros(1L) != 63;
    }

    public static void wrong_escCounts_10(long i) {
        //@ check !(Long.numberOfLeadingZeros(-1L) == 0);
    }

    public static void wrong_escCounts_11(long i) {
        //@ check Long.numberOfTrailingZeros(0L) != 64;
    }

    public static void wrong_escCounts_12(long i) {
        //@ check Long.numberOfTrailingZeros(8L) != 3;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_1(long i) {
        //@ check Long.hashCode(5L) != 5;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_2(long i) {
        //@ check !(Long.hashCode(-1L) == 0);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_3(long i) {
        //@ check !(Long.hashCode(1L << 32) == 1);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_4(long i) {
        //@ check !(Long.rotateLeft(i, 64) == i);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_5(long i) {
        //@ check !(Long.rotateRight(1L, 1) == Long.MIN_VALUE);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_6(long i) {
        //@ check !(Long.rotateRight(Long.rotateLeft(i, 9), 9) == i);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_7(long i) {
        //@ check Long.reverseBytes(0x0102_0304_0506_0708L) != 0x0807_0605_0403_0201L;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_8(long i) {
        //@ check Long.reverse(1L) != Long.MIN_VALUE;
    }

    public static void wrong_compare_1() {
        //@ check !(Long.compare(3L, 5L) == -1 && Long.compare(5L, 5L) == 0 && Long.compare(5L, 3L) == 1);
    }

    public static void wrong_compare_2() {
        //@ check !(Long.compare(Long.MIN_VALUE, Long.MAX_VALUE) == -1 && Long.compare(-1L, Long.MIN_VALUE) == 1);
    }

    // The narrowing methods keep the low-order bits (#1359)
    public static void narrowing() {
        Long a = (1L << 40) + 300;
        int i = a.intValue();
        //@ check i == 300;
        short s = a.shortValue();
        //@ check s == 300;
        byte b = a.byteValue();
        //@ check b == 44;
    }

    public static void hash() {
        Long a = 1L << 32;
        int h = a.hashCode();
        //@ check h == 1;
    }

    public static void signedInt() {
        //-RAC@ check Long.asSignedInt(5L) == 5;
        //-RAC@ check Long.asSignedInt(0x8000_0000L) == Integer.MIN_VALUE;
        //-RAC@ check Long.asSignedInt(0xffff_ffffL) == -1;
    }

    public static void wrong_narrowing_1() {
        Long a = (1L << 40) + 300;
        int i = a.intValue();
        //@ check i != 300;
    }

    public static void wrong_narrowing_2() {
        Long a = (1L << 40) + 300;
        short s = a.shortValue();
        //@ check s != 300;
    }

    public static void wrong_narrowing_3() {
        Long a = (1L << 40) + 300;
        byte b = a.byteValue();
        //@ check b != 44;
    }

    public static void wrong_hash() {
        Long a = 1L << 32;
        int h = a.hashCode();
        //@ check h != 1;
    }

    public static void wrong_signedInt() {
        //-RAC@ check Long.asSignedInt(0xffff_ffffL) != -1;
    }
}
