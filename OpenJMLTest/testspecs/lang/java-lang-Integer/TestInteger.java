@org.jmlspecs.annotation.NullableByDefault
public class TestInteger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10,42,-7);
        wrong_esc_1(10,42,-7);
        wrong_esc_2(10,42,-7);
        wrong_esc_3(10,42,-7);
        wrong_esc_4(10,42,-7);
        wrong_esc_5(10,42,-7);
        wrong_esc_6(10,42,-7);
        wrong_esc_7(10,42,-7);
        wrong_esc_8(10,42,-7);
        wrong_esc_9(10,42,-7);
        wrong_esc_10(10,42,-7);
        wrong_esc_11(10,42,-7);
        wrong_esc_12(10,42,-7);
        wrong_esc_13(10,42,-7);
        wrong_esc_14(10,42,-7);
        wrong_esc_15(10,42,-7);
        wrong_esc_16(10,42,-7);
        wrong_esc_17(10,42,-7);
        wrong_esc_18(10,42,-7);
        wrong_esc_19(10,42,-7);
        wrong_esc_20(10,42,-7);
        wrong_esc_21(10,42,-7);
        wrong_esc_22(10,42,-7);
        wrong_esc_23(10,42,-7);
        wrong_esc_24(10,42,-7);
        wrong_esc_25(10,42,-7);
        wrong_esc_26(10,42,-7);
        wrong_esc_27(10,42,-7);
        wrong_esc_28(10,42,-7);
        wrong_esc_29(10,42,-7);
        escUnsigned(3, -5);
        wrong_escUnsigned_1(3, -5);
        wrong_escUnsigned_2(3, -5);
        wrong_escUnsigned_3(3, -5);
        wrong_escUnsigned_4(3, -5);
        wrong_escUnsigned_5(3, -5);
        wrong_escUnsigned_6(3, -5);
        wrong_escUnsigned_7(3, -5);
        wrong_escUnsigned_8(3, -5);
        wrong_escUnsigned_9(3, -5);
        escCounts();
        wrong_escCounts_1();
        wrong_escCounts_2();
        wrong_escCounts_3();
        wrong_escCounts_4();
        wrong_escCounts_5();
        wrong_escCounts_6();
        wrong_escCounts_7();
        wrong_escCounts_8();
        wrong_escCounts_9();
        wrong_escCounts_10();
        escBits(0x1234_5678);
        wrong_escBits_1(0x1234_5678);
        wrong_escBits_2(0x1234_5678);
        wrong_escBits_3(0x1234_5678);
        wrong_escBits_4(0x1234_5678);
        wrong_escBits_5(0x1234_5678);
        wrong_escBits_6(0x1234_5678);
        wrong_escBits_7(0x1234_5678);
        compare();
        wrong_compare_1();
        wrong_compare_2();
        toHexNegative();
        toOctalNegative();
        toBinaryNegative();
        wrong_toHexNegative();
        wrong_toOctalNegative();
        wrong_toBinaryNegative();
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void esc(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        //@ check a != null;
        //@ check b != null;
        // @ check a != b; // Does not necessarily hold
        //@ check a.intValue() == b.intValue();
        //@ check a.equals(b);
        //@ check a.intValue() != c.intValue();
        //@ check !a.equals(c);
        //@ check ((int)a) == i;
        int k = b;
        //@ check k == i;
        //@ check a.equals(b);
        //@ check !a.equals(c);
        //@ check !a.equals(null);
        //@ check Integer.MIN_VALUE == -2147483648;
        //@ check Integer.MAX_VALUE == 2147483647;
        //@ check Integer.BYTES == 4;
        //@ check Integer.SIZE == 32;
        //@ check Integer.TYPE == int.class;

        //@ check \typeof(a) == \type(Integer);
        //@ check \typeof(a) <: \type(Number);
        //@ check \typeof(a) != \type(Object);

        int s = i+j;
        //@ check Integer.sum(i,j) == s;
        //@ check Integer.max(i,j) == (i>j ? i : j);
        //@ check Integer.min(i,j) == (i<j ? i : j);
        //-RAC@ check z.intValue() == z.theInteger;
        byte by = (byte)z.intValue();
        //@ check z.byteValue() == by;
        long lg = (long)z.intValue();
        //@ check z.longValue() == lg;
        short sh = (short)z.intValue();
        //@ check z.shortValue() == sh;
        //@ check Integer.signum(i) == (i > 0 ? 1 : i == 0 ? 0 : -1);

        //@ check z.hashCode() == z.intValue();
        //@ check Integer.hashCode(j) == j;
        // TODO - doubleValue, floatValue, compareTo
        // compare, compareUnsigned, divideUnsigned, remainderUnsigned: escUnsigned
        // lowestOneBit, numberOfLeadingZeros, numberOfTrailingZeros, reverse, reverseBytes, rotateLeft, rotateRight: escBits
        // TODO - compress, expand

        // TODO: describeConstable, getInteger, resolveConstantDesc
        // TODO: clone, getClass

        // FIXME - string operations
        // decode, parseInt, parseUnsignedInt, valueOf
        // toBionaryString, toHexString, toOctalString, toUnsigned...

        //		String s = a.toString();
        //		int k = Integer.parseInt(s);
        //		//@ check k == i;
        //		s = Integer.toString(a);
        //		k = Integer.parseInt(s);
        //		//@ check k == i;

        //		//@ check a.hashCode() == i;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void escUnsigned(int x, int y) {
        //@ check Integer.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1);
        //@ check Integer.compare(x, x) == 0;
        //@ check Integer.compareUnsigned(-1, 1) == 1;
        //@ check Integer.compareUnsigned(1, -1) == -1;
        //@ check Integer.compareUnsigned(x, x) == 0;
        int q = Integer.divideUnsigned(-2, 2);
        //@ check q == Integer.MAX_VALUE;
        int r = Integer.remainderUnsigned(-1, 10); // 4294967295 % 10
        //@ check r == 5;
        //@ check Integer.divideUnsigned(7, 2) == 3;
        //@ check Integer.remainderUnsigned(7, 2) == 1;
    }

    // Stated arithmetically: no bit-vector reasoning needed
    public static void escCounts() {
        //@ check Integer.lowestOneBit(12) == 4;
        //@ check Integer.lowestOneBit(0) == 0;
        //@ check Integer.lowestOneBit(Integer.MIN_VALUE) == Integer.MIN_VALUE;
        //@ check Integer.numberOfLeadingZeros(0) == 32;
        //@ check Integer.numberOfLeadingZeros(1) == 31;
        //@ check Integer.numberOfLeadingZeros(-1) == 0;
        //@ check Integer.numberOfLeadingZeros(0x00ff_0000) == 8;
        //@ check Integer.numberOfTrailingZeros(0) == 32;
        //@ check Integer.numberOfTrailingZeros(8) == 3;
        //@ check Integer.numberOfTrailingZeros(Integer.MIN_VALUE) == 31;
    }

    // Bit-level specs: the proof of this method uses bit-vector arithmetic
    @org.jmlspecs.annotation.CodeJavaMath
    public static void escBits(int i) {
        //@ check Integer.rotateLeft(i, 32) == i;
        //@ check Integer.rotateLeft(1, 1) == 2;
        //@ check Integer.rotateRight(1, 1) == Integer.MIN_VALUE;
        //@ check Integer.rotateRight(Integer.rotateLeft(i, 5), 5) == i;
        //@ check Integer.reverseBytes(0x0102_0304) == 0x0403_0201;
        //@ check Integer.reverse(1) == Integer.MIN_VALUE;
        //@ check Integer.reverse(0x0000_000f) == 0xf000_0000;
    }

    public static void compare() {
        //@ check Integer.compare(3, 5) == -1 && Integer.compare(5, 5) == 0 && Integer.compare(Integer.MAX_VALUE, -1) == 1;
        //@ check Long.compare(-1L, Long.MIN_VALUE) == 1 && Long.compare(0L, 0L) == 0;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_1(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check a == null;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_2(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        //@ check b == null;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_3(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        // @ check a != b; // Does not necessarily hold
        //@ check a.intValue() != b.intValue();
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_4(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        // @ check a != b; // Does not necessarily hold
        //@ check !a.equals(b);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_5(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        // @ check a != b; // Does not necessarily hold
        //@ check a.intValue() == c.intValue();
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_6(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        // @ check a != b; // Does not necessarily hold
        //@ check a.equals(c);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_7(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        // @ check a != b; // Does not necessarily hold
        //@ check ((int)a) != i;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_8(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        int k = b;
        //@ check k != i;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_9(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        //@ check !a.equals(b);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_10(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check a.equals(c);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_11(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check a.equals(null);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_12(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check Integer.MIN_VALUE != -2147483648;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_13(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check Integer.MAX_VALUE != 2147483647;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_14(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check Integer.BYTES != 4;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_15(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check Integer.SIZE != 32;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_16(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check Integer.TYPE != int.class;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_17(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check !(\typeof(a) == \type(Integer));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_18(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check !(\typeof(a) <: \type(Number));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_19(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check !(\typeof(a) != \type(Object));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_20(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        int s = i+j;
        //@ check !(Integer.sum(i,j) == s);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_21(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check !(Integer.max(i,j) == (i>j ? i : j));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_22(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //@ check !(Integer.min(i,j) == (i<j ? i : j));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_23(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        //-RAC@ check z.intValue() != z.theInteger;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_24(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        //@ check z.byteValue() != by;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_25(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        long lg = (long)z.intValue();
        //@ check z.longValue() != lg;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_26(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        long lg = (long)z.intValue();
        short sh = (short)z.intValue();
        //@ check z.shortValue() != sh;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_27(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        long lg = (long)z.intValue();
        short sh = (short)z.intValue();
        //@ check !(Integer.signum(i) == (i > 0 ? 1 : i == 0 ? 0 : -1));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_28(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        long lg = (long)z.intValue();
        short sh = (short)z.intValue();
        //@ check z.hashCode() != z.intValue();
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_esc_29(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        byte by = (byte)z.intValue();
        long lg = (long)z.intValue();
        short sh = (short)z.intValue();
        //@ check Integer.hashCode(j) != j;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_1(int x, int y) {
        //@ check !(Integer.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1));
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_2(int x, int y) {
        //@ check !(Integer.compare(x, x) == 0);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_3(int x, int y) {
        //@ check !(Integer.compareUnsigned(-1, 1) == 1);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_4(int x, int y) {
        //@ check !(Integer.compareUnsigned(1, -1) == -1);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_5(int x, int y) {
        //@ check !(Integer.compareUnsigned(x, x) == 0);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_6(int x, int y) {
        int q = Integer.divideUnsigned(-2, 2);
        //@ check q != Integer.MAX_VALUE;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_7(int x, int y) {
        int q = Integer.divideUnsigned(-2, 2);
        int r = Integer.remainderUnsigned(-1, 10); // 4294967295 % 10
        //@ check r != 5;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_8(int x, int y) {
        int q = Integer.divideUnsigned(-2, 2);
        int r = Integer.remainderUnsigned(-1, 10); // 4294967295 % 10
        //@ check !(Integer.divideUnsigned(7, 2) == 3);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escUnsigned_9(int x, int y) {
        int q = Integer.divideUnsigned(-2, 2);
        int r = Integer.remainderUnsigned(-1, 10); // 4294967295 % 10
        //@ check !(Integer.remainderUnsigned(7, 2) == 1);
    }

    public static void wrong_escCounts_1() {
        //@ check Integer.lowestOneBit(12) != 4;
    }

    public static void wrong_escCounts_2() {
        //@ check Integer.lowestOneBit(0) != 0;
    }

    public static void wrong_escCounts_3() {
        //@ check Integer.lowestOneBit(Integer.MIN_VALUE) != Integer.MIN_VALUE;
    }

    public static void wrong_escCounts_4() {
        //@ check Integer.numberOfLeadingZeros(0) != 32;
    }

    public static void wrong_escCounts_5() {
        //@ check Integer.numberOfLeadingZeros(1) != 31;
    }

    public static void wrong_escCounts_6() {
        //@ check !(Integer.numberOfLeadingZeros(-1) == 0);
    }

    public static void wrong_escCounts_7() {
        //@ check Integer.numberOfLeadingZeros(0x00ff_0000) != 8;
    }

    public static void wrong_escCounts_8() {
        //@ check Integer.numberOfTrailingZeros(0) != 32;
    }

    public static void wrong_escCounts_9() {
        //@ check Integer.numberOfTrailingZeros(8) != 3;
    }

    public static void wrong_escCounts_10() {
        //@ check Integer.numberOfTrailingZeros(Integer.MIN_VALUE) != 31;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_1(int i) {
        //@ check !(Integer.rotateLeft(i, 32) == i);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_2(int i) {
        //@ check !(Integer.rotateLeft(1, 1) == 2);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_3(int i) {
        //@ check !(Integer.rotateRight(1, 1) == Integer.MIN_VALUE);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_4(int i) {
        //@ check !(Integer.rotateRight(Integer.rotateLeft(i, 5), 5) == i);
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_5(int i) {
        //@ check Integer.reverseBytes(0x0102_0304) != 0x0403_0201;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_6(int i) {
        //@ check Integer.reverse(1) != Integer.MIN_VALUE;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits_7(int i) {
        //@ check Integer.reverse(0x0000_000f) != 0xf000_0000;
    }

    public static void wrong_compare_1() {
        //@ check !(Integer.compare(3, 5) == -1 && Integer.compare(5, 5) == 0 && Integer.compare(Integer.MAX_VALUE, -1) == 1);
    }

    public static void wrong_compare_2() {
        //@ check !(Long.compare(-1L, Long.MIN_VALUE) == 1 && Long.compare(0L, 0L) == 0);
    }

    // A negative argument is written as an unsigned number (#1359)
    public static void toHexNegative() {
        String s = Integer.toHexString(-1);
        //-RAC@ check Long.parseLong(s, 16) == 0xffff_ffffL;
    }

    public static void toOctalNegative() {
        String s = Integer.toOctalString(-1);
        //-RAC@ check Long.parseLong(s, 8) == 0xffff_ffffL;
    }

    public static void toBinaryNegative() {
        String s = Integer.toBinaryString(-1);
        //-RAC@ check Long.parseLong(s, 2) == 0xffff_ffffL;
    }

    public static void wrong_toHexNegative() {
        String s = Integer.toHexString(-1);
        //-RAC@ check Long.parseLong(s, 16) == -1;
    }

    public static void wrong_toOctalNegative() {
        String s = Integer.toOctalString(-1);
        //-RAC@ check Long.parseLong(s, 8) == -1;
    }

    public static void wrong_toBinaryNegative() {
        String s = Integer.toBinaryString(-1);
        //-RAC@ check Long.parseLong(s, 2) == -1;
    }
}
