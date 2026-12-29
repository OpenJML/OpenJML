public class TestMath {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        exact();
        wrong_exact_1();
        wrong_exact_2();
        wrong_exact_3();
        wrong_exact_4();
        wrong_exact_5();
        wrong_exact_6();
        wrong_exact_7();
        exactOverflow();
        floor();
        wrong_floor_1();
        wrong_floor_2();
        wrong_floor_3();
        wrong_floor_4();
        floorNegative();
        wrong_floorNegative_1();
        wrong_floorNegative_2();
        wrong_floorNegative_3();
        wrong_floorNegative_4();
        wrong_floorNegative_5();
        copySign(-2.0, Double.NaN);
        copySign(Double.NaN, 1.0);
        copySignFloat(-2.0f, Float.NaN);
        copySignFloat(Float.NaN, 1.0f);
        wrong_copySignNaN();
        wrong_copySignOfNaN();
        gcd(12, 18);
        gcdNegative(-12, 18);
        gcdLong(12L, 18L);
        gcdBigint(12, 18);
        gcdGreatest(12, 18, 3);
        gcdGreatestLong(12L, 18L, 3L);
        gcdGreatestBigint(12, 18, 3);
        gcdValue();
        wrong_gcd_1();
        wrong_gcd_2();
        wrong_gcd_3(12, 18);
        exactOther();
        absMinMax();
        addExactInt(2, 3);
        addExactInt(Integer.MAX_VALUE, 1);
        addExactLong(2L, 3L);
        addExactLong(Long.MAX_VALUE, 1L);
        subtractExactInt(2, 3);
        subtractExactInt(Integer.MAX_VALUE, -1);
        subtractExactLong(2L, 3L);
        subtractExactLong(Long.MAX_VALUE, -1L);
        multiplyExactInt(2, 3);
        multiplyExactInt(Integer.MAX_VALUE, 2);
        multiplyExactLong(2L, 3L);
        multiplyExactLong(Long.MAX_VALUE, 2L);
        multiplyExactLongInt(2L, 3);
        multiplyExactLongInt(Long.MIN_VALUE, -1);
        incrementExactInt(5);
        incrementExactInt(Integer.MAX_VALUE);
        incrementExactLong(5L);
        incrementExactLong(Long.MAX_VALUE);
        decrementExactInt(5);
        decrementExactInt(Integer.MIN_VALUE);
        decrementExactLong(5L);
        decrementExactLong(Long.MIN_VALUE);
        negateExactInt(5);
        negateExactInt(Integer.MIN_VALUE);
        negateExactLong(5L);
        negateExactLong(Long.MIN_VALUE);
        toIntExactLong(-7L);
        toIntExactLong(Integer.MAX_VALUE + 1L);
        floorPositiveInt(7, 2);
        floorPositiveInt(-7, 2);
        floorPositiveInt(Integer.MIN_VALUE, 3);
        floorNegativeInt(7, -2);
        floorNegativeInt(-7, -2);
        floorPositiveLongInt(7, 2);
        floorPositiveLongInt(-7, 2);
        floorPositiveLongInt(Long.MIN_VALUE, 3);
        floorNegativeLongInt(7, -2);
        floorNegativeLongInt(-7, -2);
        floorPositiveLong(7, 2);
        floorPositiveLong(-7, 2);
        floorPositiveLong(Long.MIN_VALUE, 3);
        floorNegativeLong(7, -2);
        floorNegativeLong(-7, -2);
        floorSameSign(7, 2);
        absInt(5);
        absInt(-5);
        maxMinInt(2, 3);
        maxMinInt(3, 2);
        maxMinInt(3, 3);
        absLong(5);
        absLong(-5);
        maxMinLong(2, 3);
        maxMinLong(3, 2);
        maxMinLong(3, 3);
        absReal(-2);
        absBigint(Long.MIN_VALUE);
        absModelValues();
        wrong_absInt(Integer.MIN_VALUE);
        wrong_absLong(Long.MIN_VALUE);
        wrong_absReal();
        wrong_absBigint();
        wrong_max(3, 2);
        wrong_min(3, 3);
        wrong_addExact(2, -3);
        wrong_multiplyExact(2L, -3L);
        wrong_floorDiv(-7, 2);
        wrong_floorMod(-7L, 2L);
        System.out.println("DONE");
    }

    public static void exact() {
        //@ check Math.addExact(2, 3) == 5;
        //@ check Math.subtractExact(2L, 3L) == -1;
        //@ check Math.multiplyExact(-4L, 5) == -20;
        //@ check Math.multiplyExact(6, 7) == 42;
        //@ check Math.incrementExact(Integer.MAX_VALUE - 1) == Integer.MAX_VALUE;
        //@ check Math.negateExact(-5L) == 5;
        //@ check Math.toIntExact(-7L) == -7;
    }

    public static void exactOverflow() {
        try {
            Math.addExact(Long.MAX_VALUE, 1L);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.multiplyExact(1L << 40, 1L << 30);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.negateExact(Integer.MIN_VALUE);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Math.toIntExact(1L << 31);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void floor() {
        //@ check Math.floorDiv(7, 2) == 3;
        //@ check Math.floorMod(7, 2) == 1;
        //@ check Math.floorDiv(Long.MIN_VALUE, -1L) == Long.MIN_VALUE;
        //@ check Math.floorMod(10L, 5L) == 0;
    }

    public static void floorNegative() {
        //@ check Math.floorDiv(-7, 2) == -4;
        //@ check Math.floorMod(-7, 2) == 1;
        //@ check Math.floorDiv(7L, -2) == -4;
        //@ check Math.floorMod(7L, -2) == -1;
        //@ check Math.floorMod(-1_500_000_000L, 1_000_000_000L) == 500_000_000L;
        try {
            Math.floorMod(3, 0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_exact_1() {
        //@ check !(Math.addExact(2, 3) == 5);
    }

    public static void wrong_exact_2() {
        //@ check !(Math.subtractExact(2L, 3L) == -1);
    }

    public static void wrong_exact_3() {
        //@ check !(Math.multiplyExact(-4L, 5) == -20);
    }

    public static void wrong_exact_4() {
        //@ check !(Math.multiplyExact(6, 7) == 42);
    }

    public static void wrong_exact_5() {
        //@ check !(Math.incrementExact(Integer.MAX_VALUE - 1) == Integer.MAX_VALUE);
    }

    public static void wrong_exact_6() {
        //@ check !(Math.negateExact(-5L) == 5);
    }

    public static void wrong_exact_7() {
        //@ check !(Math.toIntExact(-7L) == -7);
    }

    public static void wrong_floor_1() {
        //@ check !(Math.floorDiv(7, 2) == 3);
    }

    public static void wrong_floor_2() {
        //@ check !(Math.floorMod(7, 2) == 1);
    }

    public static void wrong_floor_3() {
        //@ check !(Math.floorDiv(Long.MIN_VALUE, -1L) == Long.MIN_VALUE);
    }

    public static void wrong_floor_4() {
        //@ check !(Math.floorMod(10L, 5L) == 0);
    }

    public static void wrong_floorNegative_1() {
        //@ check !(Math.floorDiv(-7, 2) == -4);
    }

    public static void wrong_floorNegative_2() {
        //@ check !(Math.floorMod(-7, 2) == 1);
    }

    public static void wrong_floorNegative_3() {
        //@ check !(Math.floorDiv(7L, -2) == -4);
    }

    public static void wrong_floorNegative_4() {
        //@ check !(Math.floorMod(7L, -2) == -1);
    }

    public static void wrong_floorNegative_5() {
        //@ check !(Math.floorMod(-1_500_000_000L, 1_000_000_000L) == 500_000_000L);
    }

    // Non-constant arguments, so that every case of the spec is feasible
    public static void copySign(double m, double s) {
        double d = Math.copySign(m, s);
        //@ check Double.isNaN(m) ==> Double.isNaN(d);
        //@ check !Double.isNaN(m) && Double.isNaN(s) ==> d == m || d == -m;
    }

    public static void copySignFloat(float m, float s) {
        float f = Math.copySign(m, s);
        //@ check Float.isNaN(m) ==> Float.isNaN(f);
        //@ check !Float.isNaN(m) && Float.isNaN(s) ==> f == m || f == -m;
    }

    public static void wrong_copySignNaN() {
        double d = Math.copySign(-2.0, Double.NaN);
        //@ check d == 3.0;
    }

    public static void wrong_copySignOfNaN() {
        double d = Math.copySign(Double.NaN, 1.0);
        //@ check !Double.isNaN(d);
    }

    // gcd and divides are model methods without bodies, so RAC cannot execute them (#1428).
    // Feasibility checks are off where the arguments are not constants: the prover then has to find a model of
    // gcd's nonlinear specification, which may time out, depending on its seed (#1407). gcdValue has the check.
    //@ requires a > 0 && b > 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcd(int a, int b) {
        //-RAC@ check a % Math.gcd(a, b) == 0;
        //-RAC@ check b % Math.gcd(a, b) == 0;
        //-RAC@ check 0 < Math.gcd(a, b) <= a;
        //-RAC@ check Math.gcd(a, b) <= b;
    }

    //@ requires Integer.MIN_VALUE < a < 0 && b > 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdNegative(int a, int b) {
        //-RAC@ check a % Math.gcd(a, b) == 0;
        //-RAC@ check b % Math.gcd(a, b) == 0;
        //-RAC@ check 0 < Math.gcd(a, b) <= -a;
        //-RAC@ check Math.gcd(a, b) <= b;
    }

    //@ requires a > 0 && b > 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdLong(long a, long b) {
        //-RAC@ check a % Math.gcd(a, b) == 0;
        //-RAC@ check b % Math.gcd(a, b) == 0;
        //-RAC@ check 0 < Math.gcd(a, b) <= a;
        //-RAC@ check Math.gcd(a, b) <= b;
    }

    //@ requires a > 0 && b > 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdBigint(int a, int b) {
        //-RAC@ check a % Math.gcd((\bigint)a, (\bigint)b) == 0;
        //-RAC@ check b % Math.gcd((\bigint)a, (\bigint)b) == 0;
        //-RAC@ check 0 < Math.gcd((\bigint)a, (\bigint)b) <= a;
        //-RAC@ check Math.gcd((\bigint)a, (\bigint)b) <= b;
    }

    // The result is the greatest common divisor, not just a common divisor. The prover uses that part of gcd's
    // specification only for divisors c that are the subject of a divides term.
    //@ requires a > 0 && b > 0 && c > 0;
    //@ requires a % c == 0 && b % c == 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdGreatest(int a, int b, int c) {
        //-RAC@ assert Math.divides(c, a) && Math.divides(c, b);
        //-RAC@ check c <= Math.gcd(a, b);
    }

    //@ requires a > 0 && b > 0 && c > 0;
    //@ requires a % c == 0 && b % c == 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdGreatestLong(long a, long b, long c) {
        //-RAC@ assert Math.divides(c, a) && Math.divides(c, b);
        //-RAC@ check c <= Math.gcd(a, b);
    }

    //@ requires a > 0 && b > 0 && c > 0;
    //@ requires a % c == 0 && b % c == 0;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void gcdGreatestBigint(int a, int b, int c) {
        //-RAC@ assert Math.divides((\bigint)c, (\bigint)a) && Math.divides((\bigint)c, (\bigint)b);
        //-RAC@ check c <= Math.gcd((\bigint)a, (\bigint)b);
    }

    public static void gcdValue() {
        //-RAC@ assert Math.divides(6, 12) && Math.divides(6, 18);
        //-RAC@ check Math.gcd(12, 18) == 6;
    }

    // 1 is a common divisor, but not the greatest
    public static void wrong_gcd_1() {
        //-RAC@ assert Math.divides(6, 12) && Math.divides(6, 18);
        //-RAC@ check Math.gcd(12, 18) == 1;
    }

    public static void wrong_gcd_2() {
        //-RAC@ check Math.gcd(12, 18) == 12;
    }

    // Not so if a divides b
    //@ requires a > 0 && b > 0;
    public static void wrong_gcd_3(int a, int b) {
        //-RAC@ check Math.gcd(a, b) < a;
    }

    // Tests with constant arguments check that the prover can compute with the specifications (and, by RAC, that they
    // agree with Java); tests with symbolic arguments check that properties can be proved from them for all values.

    public static void exactOther() {
        //@ check Math.addExact(Long.MAX_VALUE - 1, 1L) == Long.MAX_VALUE;
        //@ check Math.subtractExact(2, 3) == -1;
        //@ check Math.multiplyExact(-4L, 5L) == -20;
        //@ check Math.incrementExact(Long.MAX_VALUE - 1) == Long.MAX_VALUE;
        //@ check Math.decrementExact(Integer.MIN_VALUE + 1) == Integer.MIN_VALUE;
        //@ check Math.decrementExact(Long.MIN_VALUE + 1) == Long.MIN_VALUE;
        //@ check Math.negateExact(Integer.MAX_VALUE) == Integer.MIN_VALUE + 1;
    }

    public static void absMinMax() {
        //@ check Math.abs(-5) == 5 && Math.abs(5) == 5 && Math.abs(0) == 0;
        //@ check Math.abs(-5L) == 5 && Math.abs(Long.MAX_VALUE) == Long.MAX_VALUE;
        //@ check Math.abs(Integer.MIN_VALUE) == Integer.MIN_VALUE;
        //@ check Math.abs(Long.MIN_VALUE) == Long.MIN_VALUE;
        //@ check Math.max(2, 3) == 3 && Math.max(-2, -3) == -2;
        //@ check Math.min(2, 3) == 2 && Math.min(-2, -3) == -3;
        //@ check Math.max(Long.MIN_VALUE, Long.MAX_VALUE) == Long.MAX_VALUE;
        //@ check Math.min(Long.MIN_VALUE, Long.MAX_VALUE) == Long.MIN_VALUE;
    }

    public static void addExactInt(int a, int b) {
        try {
            int r = Math.addExact(a, b);
            //@ check r == (\bigint)a + b;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= (\bigint)a + b <= Integer.MAX_VALUE);
        }
    }

    public static void addExactLong(long a, long b) {
        try {
            long r = Math.addExact(a, b);
            //@ check r == (\bigint)a + b;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a + b <= Long.MAX_VALUE);
        }
    }

    public static void subtractExactInt(int a, int b) {
        try {
            int r = Math.subtractExact(a, b);
            //@ check r == (\bigint)a - b;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= (\bigint)a - b <= Integer.MAX_VALUE);
        }
    }

    public static void subtractExactLong(long a, long b) {
        try {
            long r = Math.subtractExact(a, b);
            //@ check r == (\bigint)a - b;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a - b <= Long.MAX_VALUE);
        }
    }

    public static void multiplyExactInt(int a, int b) {
        try {
            int r = Math.multiplyExact(a, b);
            //@ check r == (\bigint)a * b;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= (\bigint)a * b <= Integer.MAX_VALUE);
        }
    }

    public static void multiplyExactLong(long a, long b) {
        try {
            long r = Math.multiplyExact(a, b);
            //@ check r == (\bigint)a * b;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a * b <= Long.MAX_VALUE);
        }
    }

    public static void multiplyExactLongInt(long a, int b) {
        try {
            long r = Math.multiplyExact(a, b);
            //@ check r == (\bigint)a * b;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a * b <= Long.MAX_VALUE);
        }
    }

    public static void incrementExactInt(int a) {
        try {
            int r = Math.incrementExact(a);
            //@ check r == (\bigint)a + 1;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= (\bigint)a + 1 <= Integer.MAX_VALUE);
        }
    }

    public static void incrementExactLong(long a) {
        try {
            long r = Math.incrementExact(a);
            //@ check r == (\bigint)a + 1;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a + 1 <= Long.MAX_VALUE);
        }
    }

    public static void decrementExactInt(int a) {
        try {
            int r = Math.decrementExact(a);
            //@ check r == (\bigint)a - 1;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= (\bigint)a - 1 <= Integer.MAX_VALUE);
        }
    }

    public static void decrementExactLong(long a) {
        try {
            long r = Math.decrementExact(a);
            //@ check r == (\bigint)a - 1;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= (\bigint)a - 1 <= Long.MAX_VALUE);
        }
    }

    public static void negateExactInt(int a) {
        try {
            int r = Math.negateExact(a);
            //@ check r == -(\bigint)a;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= -(\bigint)a <= Integer.MAX_VALUE);
        }
    }

    public static void negateExactLong(long a) {
        try {
            long r = Math.negateExact(a);
            //@ check r == -(\bigint)a;
        } catch (ArithmeticException e) {
            //@ check !(Long.MIN_VALUE <= -(\bigint)a <= Long.MAX_VALUE);
        }
    }

    public static void toIntExactLong(long a) {
        try {
            int r = Math.toIntExact(a);
            //@ check r == a;
        } catch (ArithmeticException e) {
            //@ check !(Integer.MIN_VALUE <= a <= Integer.MAX_VALUE);
        }
    }

    //@ requires y > 0;
    public static void floorPositiveInt(int x, int y) {
        int q = Math.floorDiv(x, y);
        int m = Math.floorMod(x, y);
        //@ check 0 <= m < y;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires y < 0 && !(x == Integer.MIN_VALUE && y == -1);
    public static void floorNegativeInt(int x, int y) {
        int q = Math.floorDiv(x, y);
        int m = Math.floorMod(x, y);
        //@ check y < m <= 0;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires y > 0;
    public static void floorPositiveLongInt(long x, int y) {
        long q = Math.floorDiv(x, y);
        int m = Math.floorMod(x, y);
        //@ check 0 <= m < y;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires y < 0 && !(x == Long.MIN_VALUE && y == -1);
    public static void floorNegativeLongInt(long x, int y) {
        long q = Math.floorDiv(x, y);
        int m = Math.floorMod(x, y);
        //@ check y < m <= 0;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires y > 0;
    public static void floorPositiveLong(long x, long y) {
        long q = Math.floorDiv(x, y);
        long m = Math.floorMod(x, y);
        //@ check 0 <= m < y;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires y < 0 && !(x == Long.MIN_VALUE && y == -1);
    public static void floorNegativeLong(long x, long y) {
        long q = Math.floorDiv(x, y);
        long m = Math.floorMod(x, y);
        //@ check y < m <= 0;
        //@ check (\bigint)q * y + m == x;
    }

    //@ requires x >= 0 && y > 0;
    public static void floorSameSign(int x, int y) {
        //@ check Math.floorDiv(x, y) == x / y;
        //@ check Math.floorMod(x, y) == x % y;
    }

    //@ requires a > Integer.MIN_VALUE;
    public static void absInt(int a) {
        int r = Math.abs(a);
        //@ check r >= 0 && (r == a || r == -a);
        //@ check r == Math.abs(-a);
    }

    public static void maxMinInt(int a, int b) {
        int max = Math.max(a, b);
        int min = Math.min(a, b);
        //@ check max >= a && max >= b && (max == a || max == b);
        //@ check min <= a && min <= b && (min == a || min == b);
        //@ check max == Math.max(b, a) && min == Math.min(b, a);
    }

    //@ requires a > Long.MIN_VALUE;
    public static void absLong(long a) {
        long r = Math.abs(a);
        //@ check r >= 0 && (r == a || r == -a);
        //@ check r == Math.abs(-a);
    }

    public static void maxMinLong(long a, long b) {
        long max = Math.max(a, b);
        long min = Math.min(a, b);
        //@ check max >= a && max >= b && (max == a || max == b);
        //@ check min <= a && min <= b && (min == a || min == b);
        //@ check max == Math.max(b, a) && min == Math.min(b, a);
    }

    // RAC cannot execute model methods without bodies (#1428)
    public static void absReal(int n) {
        //-RAC@ ghost \real x = ((\real)n) / 4;
        //-RAC@ check Math.abs(x) >= 0 && Math.abs(x) >= x;
        //-RAC@ check Math.abs(x) == x || Math.abs(x) == -x;
        //-RAC@ check Math.abs(-x) == Math.abs(x);
    }

    // RAC cannot execute model methods without bodies (#1428)
    public static void absBigint(long n) {
        //-RAC@ ghost \bigint x = (\bigint)n * 4;
        //-RAC@ ghost \bigint y = Math.abs(x);
        //-RAC@ check y >= 0 && (y == x || y == -x);
        //-RAC@ check Math.abs(-x) == y;
    }

    // RAC cannot execute model methods without bodies (#1428)
    public static void absModelValues() {
        //-RAC@ ghost \real x = -0.5;
        //-RAC@ check Math.abs(x) == 0.5;
        //-RAC@ ghost \bigint y = Long.MIN_VALUE;
        //-RAC@ check Math.abs(y) == Long.MAX_VALUE + (\bigint)1;
    }

    // Not so for the smallest value
    public static void wrong_absInt(int a) {
        //@ check Math.abs(a) >= 0;
    }

    // Not so for the smallest value
    public static void wrong_absLong(long a) {
        //@ check Math.abs(a) >= 0;
    }

    // abs of a \real was declared with a long result, which is a contradiction for a fraction
    public static void wrong_absReal() {
        //-RAC@ ghost \real x = 0.5;
        //-RAC@ ghost boolean b = Math.abs(x) >= 0;
        //-RAC@ check false;
    }

    // likewise for a \bigint outside the range of long
    public static void wrong_absBigint() {
        //-RAC@ ghost \bigint x = Long.MAX_VALUE + (\bigint)1;
        //-RAC@ ghost boolean b = Math.abs(x) >= 0;
        //-RAC@ check false;
    }

    public static void wrong_max(int a, int b) {
        //@ check Math.max(a, b) > a;
    }

    public static void wrong_min(long a, long b) {
        //@ check Math.min(a, b) < Math.max(a, b);
    }

    //@ requires -1000 < a < 1000 && -1000 < b < 1000;
    public static void wrong_addExact(int a, int b) {
        int r = Math.addExact(a, b);
        //@ check r >= a;
    }

    //@ requires -1000 < a < 1000 && -1000 < b < 1000;
    public static void wrong_multiplyExact(long a, long b) {
        long r = Math.multiplyExact(a, b);
        //@ check r >= a;
    }

    // Not so if x is negative and y does not divide it
    //@ requires y > 0;
    public static void wrong_floorDiv(int x, int y) {
        //@ check Math.floorDiv(x, y) == x / y;
    }

    // Not so if x is negative and y does not divide it
    //@ requires y > 0;
    public static void wrong_floorMod(long x, long y) {
        //@ check Math.floorMod(x, y) == x % y;
    }
}
