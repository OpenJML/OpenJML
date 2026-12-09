@org.jmlspecs.annotation.NullableByDefault
public class TestInteger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc(10,42,-7);
        wrong_esc(10,42,-7);
        escUnsigned(3, -5);
        wrong_escUnsigned(3, -5);
        escCounts();
        wrong_escCounts();
        escBits(0x1234_5678);
        wrong_escBits(0x1234_5678);
        compare();
        wrong_compare();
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
    public static void wrong_esc(int i, int j, /*@ non_null */ Integer z) {
        Integer a = Integer.valueOf(i);
        Integer c = Integer.valueOf(i+1);
        Integer b = i;
        //@ check a == null;
        //@ check b == null;
        // @ check a != b; // Does not necessarily hold
        //@ check a.intValue() != b.intValue();
        //@ check !a.equals(b);
        //@ check a.intValue() == c.intValue();
        //@ check a.equals(c);
        //@ check ((int)a) != i;
        int k = b;
        //@ check k != i;
        //@ check !a.equals(b);
        //@ check a.equals(c);
        //@ check a.equals(null);
        //@ check Integer.MIN_VALUE != -2147483648;
        //@ check Integer.MAX_VALUE != 2147483647;
        //@ check Integer.BYTES != 4;
        //@ check Integer.SIZE != 32;
        //@ check Integer.TYPE != int.class;

        //@ check !(\typeof(a) == \type(Integer));
        //@ check !(\typeof(a) <: \type(Number));
        //@ check !(\typeof(a) != \type(Object));

        int s = i+j;
        //@ check !(Integer.sum(i,j) == s);
        //@ check !(Integer.max(i,j) == (i>j ? i : j));
        //@ check !(Integer.min(i,j) == (i<j ? i : j));
        //-RAC@ check z.intValue() != z.theInteger;
        byte by = (byte)z.intValue();
        //@ check z.byteValue() != by;
        long lg = (long)z.intValue();
        //@ check z.longValue() != lg;
        short sh = (short)z.intValue();
        //@ check z.shortValue() != sh;
        //@ check !(Integer.signum(i) == (i > 0 ? 1 : i == 0 ? 0 : -1));

        //@ check z.hashCode() != z.intValue();
        //@ check Integer.hashCode(j) != j;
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
    public static void wrong_escUnsigned(int x, int y) {
        //@ check !(Integer.compare(x, y) == (x < y ? -1 : x == y ? 0 : 1));
        //@ check !(Integer.compare(x, x) == 0);
        //@ check !(Integer.compareUnsigned(-1, 1) == 1);
        //@ check !(Integer.compareUnsigned(1, -1) == -1);
        //@ check !(Integer.compareUnsigned(x, x) == 0);
        int q = Integer.divideUnsigned(-2, 2);
        //@ check q != Integer.MAX_VALUE;
        int r = Integer.remainderUnsigned(-1, 10); // 4294967295 % 10
        //@ check r != 5;
        //@ check !(Integer.divideUnsigned(7, 2) == 3);
        //@ check !(Integer.remainderUnsigned(7, 2) == 1);
    }

    public static void wrong_escCounts() {
        //@ check Integer.lowestOneBit(12) != 4;
        //@ check Integer.lowestOneBit(0) != 0;
        //@ check Integer.lowestOneBit(Integer.MIN_VALUE) != Integer.MIN_VALUE;
        //@ check Integer.numberOfLeadingZeros(0) != 32;
        //@ check Integer.numberOfLeadingZeros(1) != 31;
        //@ check !(Integer.numberOfLeadingZeros(-1) == 0);
        //@ check Integer.numberOfLeadingZeros(0x00ff_0000) != 8;
        //@ check Integer.numberOfTrailingZeros(0) != 32;
        //@ check Integer.numberOfTrailingZeros(8) != 3;
        //@ check Integer.numberOfTrailingZeros(Integer.MIN_VALUE) != 31;
    }

    @org.jmlspecs.annotation.CodeJavaMath
    public static void wrong_escBits(int i) {
        //@ check !(Integer.rotateLeft(i, 32) == i);
        //@ check !(Integer.rotateLeft(1, 1) == 2);
        //@ check !(Integer.rotateRight(1, 1) == Integer.MIN_VALUE);
        //@ check !(Integer.rotateRight(Integer.rotateLeft(i, 5), 5) == i);
        //@ check Integer.reverseBytes(0x0102_0304) != 0x0403_0201;
        //@ check Integer.reverse(1) != Integer.MIN_VALUE;
        //@ check Integer.reverse(0x0000_000f) != 0xf000_0000;
    }

    public static void wrong_compare() {
        //@ check !(Integer.compare(3, 5) == -1 && Integer.compare(5, 5) == 0 && Integer.compare(Integer.MAX_VALUE, -1) == 1);
        //@ check !(Long.compare(-1L, Long.MIN_VALUE) == 1 && Long.compare(0L, 0L) == 0);
    }
}
