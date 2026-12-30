// Tests of the floating-point methods clamp, nextDown and fma of java.lang.StrictMath, and of TAU
public class TestStrictMathFma {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        tau();
        clampConstants();
        clampDouble(5.0, 1.0, 3.0);
        clampDouble(2.0, 1.0, 3.0);
        clampDouble(Double.NaN, 1.0, 3.0);
        clampFloat(-5.0f, 1.0f, 3.0f);
        clampFloat(Float.NaN, 1.0f, 3.0f);
        clampBadLimits(5.0);
        clampBadLimitsFloat(5.0f);
        clampZeros(5.0);
        nextDownDouble(5.0);
        nextDownDouble(0.0);
        nextDownFloat(5.0f);
        nextDownFloat(0.0f);
        nextDownSpecial();
        fmaNaN(2.0, 3.0);
        fmaNaNFloat(2.0f, 3.0f);
        fmaInfinite();
        fmaFinite(2.0, 3.0, 4.0);
        fmaFinite(1.0E308, 10.0, -1.0);
        fmaFiniteFloat(2.0f, 3.0f, 4.0f);
        fmaProduct(2.0, 3.0);
        fmaZero(5.0, 7.0);
        wrong_clamp(5.0);
        wrong_clampNaN(Double.NaN);
        try {
            wrong_clampLimits(1.0f);
        } catch (IllegalArgumentException e) {
            System.out.println("CAUGHT");
        }
        wrong_nextDown(Double.NEGATIVE_INFINITY);
        wrong_nextDownFloat(0.0f);
        wrong_fma(1.0E308);
        wrong_fmaInfinite();
        random();
        wrong_random();
        System.out.println("DONE");
    }

    public static void tau() {
        //@ check StrictMath.TAU == 2.0 * StrictMath.PI;
        //@ check 6.28 < StrictMath.TAU < 6.29;
    }

    public static void clampConstants() {
        //@ check StrictMath.clamp(5.0, 1.0, 3.0) == 3.0;
        //@ check StrictMath.clamp(-5.0, 1.0, 3.0) == 1.0;
        //@ check StrictMath.clamp(2.5f, 1.0f, 3.0f) == 2.5f;
        //@ check StrictMath.clamp(2.5, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY) == 2.5;
    }

    //@ requires min < max;
    public static void clampDouble(double v, double min, double max) {
        double r = StrictMath.clamp(v, min, max);
        //@ check !Double.isNaN(v) ==> min <= r <= max;
        //@ check min <= v <= max ==> r == v;
        //@ check Double.isNaN(v) ==> Double.isNaN(r);
    }

    //@ requires min < max;
    public static void clampFloat(float v, float min, float max) {
        float r = StrictMath.clamp(v, min, max);
        //@ check !Float.isNaN(v) ==> min <= r <= max;
        //@ check min <= v <= max ==> r == v;
        //@ check Float.isNaN(v) ==> Float.isNaN(r);
    }

    public static void clampBadLimits(double v) {
        try {
            StrictMath.clamp(v, 3.0, 1.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            StrictMath.clamp(v, Double.NaN, 1.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            StrictMath.clamp(v, 1.0, Double.NaN);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    // Feasibility checks are off: the returns in the inlined specification of Float.compare are reported as infeasible (#1443)
    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void clampBadLimitsFloat(float v) {
        try {
            StrictMath.clamp(v, 3.0f, 1.0f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            StrictMath.clamp(v, Float.NaN, 1.0f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    // -0.0 counts as less than 0.0
    public static void clampZeros(double v) {
        double r = StrictMath.clamp(v, -0.0, 0.0);
        //@ check !Double.isNaN(v) ==> r == 0.0;
        try {
            StrictMath.clamp(v, 0.0, -0.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    //@ requires Double.isFinite(d);
    public static void nextDownDouble(double d) {
        double r = StrictMath.nextDown(d);
        //@ check r < d;
    }

    //@ requires Float.isFinite(f);
    public static void nextDownFloat(float f) {
        float r = StrictMath.nextDown(f);
        //@ check r < f;
    }

    public static void nextDownSpecial() {
        double d = StrictMath.nextDown(Double.POSITIVE_INFINITY);
        //@ check d == Double.MAX_VALUE;
        d = StrictMath.nextDown(Double.NEGATIVE_INFINITY);
        //@ check d == Double.NEGATIVE_INFINITY;
        d = StrictMath.nextDown(Double.NaN);
        //@ check Double.isNaN(d);
        float f = StrictMath.nextDown(Float.POSITIVE_INFINITY);
        //@ check f == Float.MAX_VALUE;
        f = StrictMath.nextDown(Float.NaN);
        //@ check Float.isNaN(f);
    }

    public static void fmaNaN(double a, double b) {
        double r = StrictMath.fma(Double.NaN, a, b);
        //@ check Double.isNaN(r);
        r = StrictMath.fma(a, b, Double.NaN);
        //@ check Double.isNaN(r);
    }

    public static void fmaNaNFloat(float a, float b) {
        float r = StrictMath.fma(a, Float.NaN, b);
        //@ check Float.isNaN(r);
    }

    public static void fmaInfinite() {
        double r = StrictMath.fma(Double.POSITIVE_INFINITY, 0.0, 1.0);
        //@ check Double.isNaN(r);
        r = StrictMath.fma(Double.POSITIVE_INFINITY, -2.0, 1.0);
        //@ check r == Double.NEGATIVE_INFINITY;
        r = StrictMath.fma(1.0E300, 1.0E300, Double.NEGATIVE_INFINITY); // the product alone would overflow
        //@ check r == Double.NEGATIVE_INFINITY;
        r = StrictMath.fma(Double.POSITIVE_INFINITY, 2.0, Double.NEGATIVE_INFINITY);
        //@ check Double.isNaN(r);
        float f = StrictMath.fma(2.0f, 3.0f, Float.POSITIVE_INFINITY);
        //@ check f == Float.POSITIVE_INFINITY;
    }

    //@ requires Double.isFinite(a) && Double.isFinite(b) && Double.isFinite(c);
    public static void fmaFinite(double a, double b, double c) {
        double r = StrictMath.fma(a, b, c);
        //@ check !Double.isNaN(r);
    }

    //@ requires Float.isFinite(a) && Float.isFinite(b) && Float.isFinite(c);
    public static void fmaFiniteFloat(float a, float b, float c) {
        float r = StrictMath.fma(a, b, c);
        //@ check !Float.isNaN(r);
    }

    //@ requires Double.isFinite(a) && Double.isFinite(b) && a >= 0 && b >= 0;
    public static void fmaProduct(double a, double b) {
        double r = StrictMath.fma(a, b, 0.0);
        //@ check r >= 0;
        r = StrictMath.fma(-a, b, 0.0);
        //@ check r <= 0;
    }

    //@ requires Double.isFinite(b) && Double.isFinite(c);
    public static void fmaZero(double b, double c) {
        double r = StrictMath.fma(0.0, b, c);
        //@ check r == c;
    }

    //@ requires !Double.isNaN(v);
    public static void wrong_clamp(double v) {
        double r = StrictMath.clamp(v, 1.0, 3.0);
        //@ check r == v;
    }

    public static void wrong_clampNaN(double v) {
        double r = StrictMath.clamp(v, 1.0, 3.0);
        //@ check 1.0 <= r <= 3.0;
    }

    //@ requires !Float.isNaN(max);
    public static void wrong_clampLimits(float max) {
        StrictMath.clamp(5.0f, 3.0f, max);
    }

    public static void wrong_nextDown(double d) {
        double r = StrictMath.nextDown(d);
        //@ check r < d;
    }

    //@ requires Float.isFinite(f);
    public static void wrong_nextDownFloat(float f) {
        float r = StrictMath.nextDown(f);
        //@ check r >= f;
    }

    // The result may overflow
    //@ requires Double.isFinite(a);
    public static void wrong_fma(double a) {
        double r = StrictMath.fma(a, 10.0, 0.0);
        //@ check Double.isFinite(r);
    }

    public static void wrong_fmaInfinite() {
        double r = StrictMath.fma(Double.POSITIVE_INFINITY, 0.0, 1.0);
        //@ check r == Double.POSITIVE_INFINITY;
    }

    public static void random() {
        double d = StrictMath.random();
        //@ check 0.0 <= d < 1.0;
    }

    public static void wrong_random() {
        double d = StrictMath.random();
        //@ check d < 0.0;
    }
}
