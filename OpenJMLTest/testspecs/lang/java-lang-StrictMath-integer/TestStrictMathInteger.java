// Tests of the integer methods of java.lang.StrictMath added since Java 9: ceiling division, exact division, clamp, wide products.
// Constant arguments check that the prover can compute with the specifications (and, by RAC, that they agree with Java);
// symbolic arguments check that properties can be proved from them for all values.
public class TestStrictMathInteger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ceilDiv();
        ceilMod();
        exactQuotients();
        absExact();
        clamp();
        products();
        ceilDivInt(-7);
        ceilDivInt(7);
        ceilDivLong(9L);
        ceilModInt(-7);
        ceilModInt(7);
        ceilModLongInt(8L);
        ceilModLong(-8L);
        divideExactInt(7, -2);
        divideExactInt(7, 0);
        divideExactInt(Integer.MIN_VALUE, -1);
        divideExactLong(7L, -2L);
        divideExactLong(7L, 0L);
        divideExactLong(Long.MIN_VALUE, -1L);
        floorDivExactInt(-7);
        floorDivExactInt(Integer.MIN_VALUE);
        floorDivExactLong(-7L);
        floorDivExactLong(Long.MIN_VALUE);
        ceilDivExactInt(-7);
        ceilDivExactInt(Integer.MIN_VALUE);
        ceilDivExactLong(-7L);
        ceilDivExactLong(Long.MIN_VALUE);
        absExactInt(-5);
        absExactInt(Integer.MIN_VALUE);
        absExactLong(-5L);
        absExactLong(Long.MIN_VALUE);
        clampInt(5L, 1, 3);
        clampInt(2L, 1, 3);
        clampLong(-5L, 1L, 3L);
        clampLong(2L, 1L, 3L);
        clampReversed(5L);
        multiplyFull(Integer.MIN_VALUE, Integer.MIN_VALUE);
        multiplyHighSmall(3L);
        zeroDivisors(5);
        wrong_ceilDiv(-7);
        wrong_ceilDivLimit();
        wrong_ceilMod(-7);
        wrong_divideExact(7);
        wrong_floorDivExact(-7L);
        wrong_ceilDivExact(7);
        wrong_absExact(3L);
        wrong_clamp(5L);
        wrong_multiplyFull(70000);
        wrong_multiplyHigh();
        wrong_unsignedMultiplyHigh();
        System.out.println("DONE");
    }

    public static void ceilDiv() {
        //@ check StrictMath.ceilDiv(7, 2) == 4 && StrictMath.ceilDiv(-7, 2) == -3 && StrictMath.ceilDiv(-7, -2) == 4 && StrictMath.ceilDiv(6, 2) == 3;
        //@ check StrictMath.ceilDiv(7L, 2) == 4 && StrictMath.ceilDiv(7L, -2) == -3;
        //@ check StrictMath.ceilDiv(-7L, -2L) == 4 && StrictMath.ceilDiv(0L, 5L) == 0;
        //@ check StrictMath.ceilDiv(Integer.MIN_VALUE, -1) == Integer.MIN_VALUE;
        //@ check StrictMath.ceilDiv(Long.MIN_VALUE, -1) == Long.MIN_VALUE;
        //@ check StrictMath.ceilDiv(Long.MIN_VALUE, -1L) == Long.MIN_VALUE;
    }

    public static void ceilMod() {
        //@ check StrictMath.ceilMod(7, 2) == -1 && StrictMath.ceilMod(-7, 2) == -1 && StrictMath.ceilMod(7, -2) == 1 && StrictMath.ceilMod(6, 2) == 0;
        //@ check StrictMath.ceilMod(7L, 4) == -1 && StrictMath.ceilMod(-7L, 4) == -3;
        //@ check StrictMath.ceilMod(7L, 4L) == -1 && StrictMath.ceilMod(-7L, -4L) == 1;
        //@ check StrictMath.ceilMod(Integer.MIN_VALUE, -1) == 0;
    }

    public static void exactQuotients() {
        //@ check StrictMath.divideExact(7, -2) == -3 && StrictMath.divideExact(Long.MIN_VALUE, 1L) == Long.MIN_VALUE;
        //@ check StrictMath.floorDivExact(7, -2) == -4 && StrictMath.floorDivExact(-7L, -2L) == 3;
        //@ check StrictMath.ceilDivExact(7, -2) == -3 && StrictMath.ceilDivExact(-7L, -2L) == 4;
    }

    public static void absExact() {
        //@ check StrictMath.absExact(-5) == 5 && StrictMath.absExact(0) == 0;
        //@ check StrictMath.absExact(Long.MIN_VALUE + 1) == Long.MAX_VALUE;
    }

    public static void clamp() {
        //@ check StrictMath.clamp(10L, 1, 5) == 5 && StrictMath.clamp(-10L, 1, 5) == 1 && StrictMath.clamp(3L, 1, 5) == 3;
        //@ check StrictMath.clamp(Long.MAX_VALUE, Integer.MIN_VALUE, Integer.MAX_VALUE) == Integer.MAX_VALUE;
        //@ check StrictMath.clamp(10L, 1L, 5L) == 5 && StrictMath.clamp(-10L, 1L, 5L) == 1 && StrictMath.clamp(3L, 3L, 3L) == 3;
    }

    public static void products() {
        //@ check StrictMath.multiplyFull(Integer.MIN_VALUE, Integer.MIN_VALUE) == 4611686018427387904L;
        //@ check StrictMath.multiplyHigh(4294967296L, 4294967296L) == 1;
        //@ check StrictMath.multiplyHigh(-1L, 1L) == -1 && StrictMath.multiplyHigh(-1L, -1L) == 0;
        //@ check StrictMath.unsignedMultiplyHigh(4294967296L, 4294967296L) == 1;
        //@ check StrictMath.unsignedMultiplyHigh(-1L, 1L) == 0 && StrictMath.unsignedMultiplyHigh(-1L, -1L) == -2;
    }

    public static void ceilDivInt(int x) {
        int q = StrictMath.ceilDiv(x, 4);
        //@ check 4 * q >= x && 4 * (q - 1) < x;
        //@ check x >= 0 ==> q >= 0;
    }

    public static void ceilDivLong(long x) {
        long q = StrictMath.ceilDiv(x, 4L);
        //@ check (\bigint)4 * q >= x && (\bigint)4 * (q - 1) < x;
        long qq = StrictMath.ceilDiv(x, 4);
        //@ check q == qq;
    }

    public static void ceilModInt(int x) {
        int r = StrictMath.ceilMod(x, 4);
        //@ check -4 < r <= 0;
        //@ check r == x - 4 * StrictMath.ceilDiv(x, 4);
    }

    public static void ceilModLongInt(long x) {
        int r = StrictMath.ceilMod(x, 4);
        //@ check -4 < r <= 0;
    }

    public static void ceilModLong(long x) {
        long r = StrictMath.ceilMod(x, -4L);
        //@ check 0 <= r < 4;
    }

    public static void divideExactInt(int x, int y) {
        try {
            int r = StrictMath.divideExact(x, y);
            //@ check y != 0 && r == x / y;
        } catch (ArithmeticException e) {
            //@ check y == 0 || (x == Integer.MIN_VALUE && y == -1);
        }
    }

    public static void divideExactLong(long x, long y) {
        try {
            long r = StrictMath.divideExact(x, y);
            //@ check y != 0 && r == x / y;
        } catch (ArithmeticException e) {
            //@ check y == 0 || (x == Long.MIN_VALUE && y == -1);
        }
    }

    public static void floorDivExactInt(int x) {
        try {
            int r = StrictMath.floorDivExact(x, -1);
            //@ check r == -(\bigint)x;
        } catch (ArithmeticException e) {
            //@ check x == Integer.MIN_VALUE;
        }
        //@ check StrictMath.floorDivExact(x, 4) == StrictMath.floorDiv(x, 4);
    }

    public static void floorDivExactLong(long x) {
        try {
            long r = StrictMath.floorDivExact(x, -1L);
            //@ check r == -(\bigint)x;
        } catch (ArithmeticException e) {
            //@ check x == Long.MIN_VALUE;
        }
        //@ check StrictMath.floorDivExact(x, 4L) == StrictMath.floorDiv(x, 4L);
    }

    public static void ceilDivExactInt(int x) {
        try {
            int r = StrictMath.ceilDivExact(x, -1);
            //@ check r == -(\bigint)x;
        } catch (ArithmeticException e) {
            //@ check x == Integer.MIN_VALUE;
        }
        //@ check StrictMath.ceilDivExact(x, 4) == StrictMath.ceilDiv(x, 4);
    }

    public static void ceilDivExactLong(long x) {
        try {
            long r = StrictMath.ceilDivExact(x, -1L);
            //@ check r == -(\bigint)x;
        } catch (ArithmeticException e) {
            //@ check x == Long.MIN_VALUE;
        }
        //@ check StrictMath.ceilDivExact(x, 4L) == StrictMath.ceilDiv(x, 4L);
    }

    public static void absExactInt(int a) {
        try {
            int r = StrictMath.absExact(a);
            //@ check r >= 0 && (r == a || r == -a);
        } catch (ArithmeticException e) {
            //@ check a == Integer.MIN_VALUE;
        }
    }

    public static void absExactLong(long a) {
        try {
            long r = StrictMath.absExact(a);
            //@ check r >= 0 && (r == a || r == -a);
        } catch (ArithmeticException e) {
            //@ check a == Long.MIN_VALUE;
        }
    }

    //@ requires min <= max;
    public static void clampInt(long v, int min, int max) {
        int r = StrictMath.clamp(v, min, max);
        //@ check min <= r <= max;
        //@ check min <= v <= max ==> r == v;
    }

    //@ requires min <= max;
    public static void clampLong(long v, long min, long max) {
        long r = StrictMath.clamp(v, min, max);
        //@ check min <= r <= max;
        //@ check min <= v <= max ==> r == v;
    }

    public static void clampReversed(long v) {
        try {
            StrictMath.clamp(v, 3, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            StrictMath.clamp(v, 3L, 1L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void multiplyFull(int x, int y) {
        long r = StrictMath.multiplyFull(x, y);
        //@ check r == (\bigint)x * y;
    }

    //@ requires 0 <= x <= Integer.MAX_VALUE;
    public static void multiplyHighSmall(long x) {
        long h = StrictMath.multiplyHigh(x, 1000L);
        //@ check h == 0;
        h = StrictMath.unsignedMultiplyHigh(x, 1000L);
        //@ check h == 0;
    }

    public static void zeroDivisors(int x) {
        try {
            StrictMath.ceilDiv(x, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            StrictMath.ceilMod(x, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            StrictMath.floorDivExact(x, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            StrictMath.ceilDivExact(x, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    // Not so if both are negative and x is not a multiple of 4
    public static void wrong_ceilDiv(int x) {
        int q = StrictMath.ceilDiv(x, -4);
        //@ check q == x / -4;
    }

    public static void wrong_ceilDivLimit() {
        //@ check StrictMath.ceilDiv(Integer.MIN_VALUE, -1) > 0;
    }

    public static void wrong_ceilMod(int x) {
        int r = StrictMath.ceilMod(x, 4);
        //@ check r >= 0;
    }

    public static void wrong_divideExact(int x) {
        //@ check StrictMath.divideExact(x, 2) * 2 == x;
    }

    public static void wrong_floorDivExact(long x) {
        //@ check StrictMath.floorDivExact(x, 4L) == x / 4;
    }

    public static void wrong_ceilDivExact(int x) {
        //@ check StrictMath.ceilDivExact(x, 4) == x / 4;
    }

    //@ requires a > Long.MIN_VALUE;
    public static void wrong_absExact(long a) {
        //@ check StrictMath.absExact(a) == -a;
    }

    public static void wrong_clamp(long v) {
        //@ check StrictMath.clamp(v, 1L, 3L) == v;
    }

    public static void wrong_multiplyFull(int x) {
        long r = StrictMath.multiplyFull(x, x);
        //@ check r <= Integer.MAX_VALUE && r > x;
    }

    public static void wrong_multiplyHigh() {
        //@ check StrictMath.multiplyHigh(-1L, 1L) == 0;
    }

    public static void wrong_unsignedMultiplyHigh() {
        //@ check StrictMath.unsignedMultiplyHigh(-1L, -1L) == 0;
    }
}
