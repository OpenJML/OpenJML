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
}
