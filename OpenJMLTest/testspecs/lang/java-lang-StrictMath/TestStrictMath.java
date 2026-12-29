// Tests that the sign and the range of the results of the numerical methods of java.lang.StrictMath can be proved.
// The specifications do not define the results themselves. The same tests as in java-lang-Math-numeric,
// and tests of methods that call those of Math.
// Feasibility checks are off where they time out or report returns of inlined model methods as infeasible (#1443).
// main does not call expm1 with a large argument: RAC takes -1.0 in its specification as a \real, not comparable to infinity (#1450).
public class TestStrictMath {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sin(2.5);
        sin(-0.5);
        sin(0.0);
        sin(1000.0);
        cos(2.5);
        cos(-0.5);
        cos(0.0);
        cos(1000.0);
        tan(2.5);
        tan(-0.5);
        tan(0.0);
        tan(1000.0);
        asin(0.5);
        asin(-1.0);
        asin(0.0);
        acos(0.5);
        acos(-1.0);
        acos(0.0);
        atan(2.5);
        atan(-0.5);
        atan(0.0);
        atan(1000.0);
        toRadians(2.5);
        toRadians(-0.5);
        toRadians(0.0);
        toRadians(1000.0);
        toDegrees(2.5);
        toDegrees(-0.5);
        toDegrees(0.0);
        toDegrees(1000.0);
        exp(2.5);
        exp(-0.5);
        exp(0.0);
        exp(1000.0);
        log(2.5);
        log(0.5);
        log(1.0);
        log10(2.5);
        log10(0.5);
        log10(1.0);
        log1p(2.5);
        log1p(-0.5);
        log1p(0.0);
        expm1(2.5);
        expm1(-0.5);
        expm1(0.0);
        sinh(2.5);
        sinh(-0.5);
        sinh(0.0);
        sinh(1000.0);
        cosh(2.5);
        cosh(-0.5);
        cosh(0.0);
        cosh(1000.0);
        tanh(2.5);
        tanh(-0.5);
        tanh(0.0);
        tanh(1000.0);
        cbrt(2.5);
        cbrt(-0.5);
        cbrt(0.0);
        cbrt(1000.0);
        hypot(3.0, -4.0);
        hypot(0.0, 0.0);
        atan2(1.0, -1.0);
        atan2(-1.0, 2.0);
        powPositiveBase(2.0, 3.0);
        powPositiveBase(0.5, 2.0);
        powSquare(-3.0);
        powSquare(2.0);
        wrong_exp(-1000.0);
        wrong_cosh(1000.0);
        wrong_log(0.5);
        wrong_hypot(1.0E308, 1.7E308);
        wrong_atan2(-1.0, 1.0);
        wrong_powCube(-2.0);
        addExact(3, -4);
        addExactOverflow(3);
        floorDivMod(-7);
        floorDivMod(8);
        signum(2.5);
        signum(-2.5);
        signum(0.0);
        ulp(2.5);
        ulp(0.0);
        copySign(2.5);
        copySign(-2.5);
        copySignOfNaN(2.5);
        copySignOfNaN(-2.5);
        next(2.5);
        next(0.0);
        getExponent(2.5);
        getExponent(0.0);
        scalb(2.5);
        wrong_floorMod(7, -3);
        wrong_copySignOfNaN(-2.5);
        wrong_ulp(1.0E300);
        System.out.println("DONE");
    }

    //@ requires Double.isFinite(a);
    public static void sin(double a) {
        double r = StrictMath.sin(a);
        //@ check -1 <= r <= 1;
    }

    //@ requires Double.isFinite(a);
    public static void cos(double a) {
        double r = StrictMath.cos(a);
        //@ check -1 <= r <= 1;
    }

    //@ requires Double.isFinite(a);
    public static void tan(double a) {
        double r = StrictMath.tan(a);
        //@ check Double.isFinite(r);
    }

    //@ requires -1 <= a <= 1;
    public static void asin(double a) {
        double r = StrictMath.asin(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check -StrictMath.PI/2 <= r <= StrictMath.PI/2;
    }

    //@ requires -1 <= a <= 1;
    public static void acos(double a) {
        double r = StrictMath.acos(a);
        //@ check 0 <= r <= StrictMath.PI;
    }

    //@ requires Double.isFinite(a);
    public static void atan(double a) {
        double r = StrictMath.atan(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check -StrictMath.PI/2 <= r <= StrictMath.PI/2;
    }

    //@ requires Double.isFinite(a);
    public static void toRadians(double a) {
        double r = StrictMath.toRadians(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
    }

    //@ requires Double.isFinite(a);
    public static void toDegrees(double a) {
        double r = StrictMath.toDegrees(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
    }

    //@ requires Double.isFinite(a);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void exp(double a) {
        double r = StrictMath.exp(a);
        //@ check r >= 0;
        //@ check a >= 0 ==> r >= 1;
        //@ check a <= 0 ==> r <= 1;
    }

    //@ requires 0 < a < Double.POSITIVE_INFINITY;
    public static void log(double a) {
        double r = StrictMath.log(a);
        //@ check Double.isFinite(r);
        //@ check a >= 1 ==> r >= 0;
        //@ check a <= 1 ==> r <= 0;
    }

    //@ requires 0 < a < Double.POSITIVE_INFINITY;
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void log10(double a) {
        double r = StrictMath.log10(a);
        //@ check Double.isFinite(r);
        //@ check a >= 1 ==> r >= 0;
        //@ check a <= 1 ==> r <= 0;
    }

    //@ requires -1 < a < Double.POSITIVE_INFINITY;
    public static void log1p(double a) {
        double r = StrictMath.log1p(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check Double.isFinite(r);
    }

    //@ requires Double.isFinite(a);
    public static void expm1(double a) {
        double r = StrictMath.expm1(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check r >= -1;
    }

    //@ requires Double.isFinite(a);
    public static void sinh(double a) {
        double r = StrictMath.sinh(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
    }

    //@ requires Double.isFinite(a);
    public static void cosh(double a) {
        double r = StrictMath.cosh(a);
        //@ check r >= 1;
    }

    //@ requires Double.isFinite(a);
    public static void tanh(double a) {
        double r = StrictMath.tanh(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check -1 <= r <= 1;
    }

    //@ requires Double.isFinite(a);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void cbrt(double a) {
        double r = StrictMath.cbrt(a);
        //@ check a >= 0 ==> r >= 0;
        //@ check a <= 0 ==> r <= 0;
        //@ check Double.isFinite(r);
    }

    //@ requires Double.isFinite(x) && Double.isFinite(y);
    public static void hypot(double x, double y) {
        double r = StrictMath.hypot(x, y);
        //@ check r >= 0;
        //@ check r >= x && r >= -x && r >= y && r >= -y;
    }

    //@ requires Double.isFinite(x) && Double.isFinite(y);
    public static void atan2(double y, double x) {
        double r = StrictMath.atan2(y, x);
        //@ check -StrictMath.PI <= r <= StrictMath.PI;
        //@ check y > 0 ==> r >= 0;
        //@ check y < 0 ==> r <= 0;
        //@ check x > 0 ==> -StrictMath.PI/2 <= r <= StrictMath.PI/2;
    }

    //@ requires 0 < x < Double.POSITIVE_INFINITY && Double.isFinite(y);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void powPositiveBase(double x, double y) {
        double r = StrictMath.pow(x, y);
        //@ check r >= 0;
        //@ check x >= 1 && y >= 0 ==> r >= 1;
        //@ check x <= 1 && y >= 0 ==> r <= 1;
    }

    //@ requires Double.isFinite(x);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void powSquare(double x) {
        //@ check StrictMath.pow(x, 2.0) >= 0;
    }

    //@ requires Integer.MIN_VALUE <= x + y <= Integer.MAX_VALUE;
    public static void addExact(int x, int y) {
        int r = StrictMath.addExact(x, y);
        //@ check r - y == x;
    }

    //@ requires x > 0;
    public static void addExactOverflow(int x) {
        try {
            StrictMath.addExact(Integer.MAX_VALUE, x);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void floorDivMod(int x) {
        int q = StrictMath.floorDiv(x, 3);
        int m = StrictMath.floorMod(x, 3);
        //@ check 0 <= m < 3;
        //@ check 3 * q + m == x;
        //@ check StrictMath.floorDiv(-7, 3) == -3;
    }

    //@ requires Double.isFinite(a);
    public static void signum(double a) {
        double r = StrictMath.signum(a);
        //@ check a > 0 ==> r == 1.0;
        //@ check a < 0 ==> r == -1.0;
        //@ check a == 0 ==> r == 0.0;
    }

    //@ requires Double.isFinite(a);
    public static void ulp(double a) {
        //@ check StrictMath.ulp(a) > 0;
    }

    //@ requires Double.isFinite(a);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void copySign(double a) {
        //@ check StrictMath.copySign(a, -1.0) <= 0;
        //@ check StrictMath.copySign(a, 1.0) >= 0;
    }

    // StrictMath takes a NaN sign as positive; for Math the sign is not specified
    //@ requires Double.isFinite(a);
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void copySignOfNaN(double a) {
        //@ check StrictMath.copySign(a, Double.NaN) >= 0;
    }

    //@ requires Double.isFinite(a);
    public static void next(double a) {
        //@ check StrictMath.nextUp(a) > a;
        //@ check StrictMath.nextAfter(a, Double.NEGATIVE_INFINITY) < a;
    }

    //@ requires Double.isFinite(a);
    public static void getExponent(double a) {
        int r = StrictMath.getExponent(a);
        //@ check Double.MIN_EXPONENT - 1 <= r <= Double.MAX_EXPONENT;
    }

    //@ requires Double.isFinite(a);
    public static void scalb(double a) {
        double r = StrictMath.scalb(a, 2);
        //@ check a > 0 ==> r >= 0;
    }

    // Not so if the result underflows to 0
    //@ requires Double.isFinite(a);
    public static void wrong_exp(double a) {
        //@ check StrictMath.exp(a) > 0;
    }

    // Not so if the result overflows
    //@ requires Double.isFinite(a);
    public static void wrong_cosh(double a) {
        //@ check Double.isFinite(StrictMath.cosh(a));
    }

    // Not so for an argument less than 1
    //@ requires 0 < a < Double.POSITIVE_INFINITY;
    public static void wrong_log(double a) {
        //@ check StrictMath.log(a) >= 0;
    }

    // Not so if the result overflows
    //@ requires Double.isFinite(x) && Double.isFinite(y);
    public static void wrong_hypot(double x, double y) {
        //@ check Double.isFinite(StrictMath.hypot(x, y));
    }

    //@ requires Double.isFinite(x) && Double.isFinite(y);
    public static void wrong_atan2(double y, double x) {
        //@ check StrictMath.atan2(y, x) >= 0;
    }

    // Not so for a negative argument
    //@ requires Double.isFinite(x);
    public static void wrong_powCube(double x) {
        //@ check StrictMath.pow(x, 3.0) >= 0;
    }

    // Not so for a negative divisor
    //@ requires y != 0;
    public static void wrong_floorMod(int x, int y) {
        //@ check StrictMath.floorMod(x, y) >= 0;
    }

    //@ requires Double.isFinite(a);
    public static void wrong_copySignOfNaN(double a) {
        //@ check StrictMath.copySign(a, Double.NaN) == a;
    }

    //@ requires Double.isFinite(a);
    public static void wrong_ulp(double a) {
        //@ check StrictMath.ulp(a) <= 1.0;
    }
}
