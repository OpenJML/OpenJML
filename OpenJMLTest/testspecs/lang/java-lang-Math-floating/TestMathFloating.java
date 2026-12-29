// Tests of the floating-point methods of java.lang.Math (see java-lang-Math for the others). Methods named ...Values
// check that the prover can compute with constants; the others that properties can be proved for all values.
// Feasibility checks are off for constants: they report the untaken branches as infeasible (#1443).
// RAC takes -a and 1/a in specifications as \real operations, which have no infinite values, but ESC takes them as double
// operations; so main passes no infinite values to the abs methods, and the sign-of-zero check is for ESC only.
// Not tested here, because the prover times out: round with constants, sqrt with a symbolic argument.
public class TestMathFloating {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        absValues();
        absZeroSign();
        maxMinValues();
        signumValues();
        floorValues();
        ceilValues();
        rintValues();
        sqrtValues();
        trigValues();
        expLogValues();
        absDouble(-2.5);
        absDouble(-0.0);
        absDouble(Double.NaN);
        signumDouble(-2.5);
        signumDouble(-0.0);
        signumDouble(Double.NaN);
        maxMinDouble(-2.5, 2.5);
        maxMinDouble(Double.NaN, -2.5);
        absFloat(-2.5f);
        absFloat(-0.0f);
        absFloat(Float.NaN);
        signumFloat(-2.5f);
        signumFloat(-0.0f);
        signumFloat(Float.NaN);
        maxMinFloat(-2.5f, 2.5f);
        maxMinFloat(Float.NaN, -2.5f);
        floorBound(-2.5);
        floorBound(3.0);
        ceilBound(-2.5);
        ceilBound(3.0);
        sinCosRange(2.5);
        nanArgument(Double.NaN);
        wrong_absNaN(Double.NaN);
        wrong_absFloat(-2.5f);
        wrong_maxNaN(1.0, Double.NaN);
        wrong_signumZero(0.0);
        wrong_floorStrict(3.0);
        wrong_sinRange(-1.0);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void absValues() {
        //@ check Math.abs(-2.5) == 2.5 && Math.abs(2.5f) == 2.5f;
        //@ check Math.abs(Double.NEGATIVE_INFINITY) == Double.POSITIVE_INFINITY;
        //@ check Double.isNaN(Math.abs(Double.NaN));
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void absZeroSign() {
        //-RAC@ check 1/Math.abs(-0.0) == Double.POSITIVE_INFINITY;
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void maxMinValues() {
        //@ check Math.max(1.0, 2.0) == 2.0 && Math.min(1.0, 2.0) == 1.0;
        //@ check Math.max(1.0f, 2.0f) == 2.0f && Math.min(1.0f, 2.0f) == 1.0f;
        //@ check Double.isNaN(Math.max(1.0, Double.NaN));
        //@ check Double.isNaN(Math.min(Double.NaN, 1.0));
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void signumValues() {
        //@ check Math.signum(-3.0) == -1.0 && Math.signum(3.0f) == 1.0f && Math.signum(0.0) == 0.0;
        //@ check Double.isNaN(Math.signum(Double.NaN));
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void floorValues() {
        //@ check Math.floor(2.5) == 2.0;
        //@ check Math.floor(-2.5) == -3.0;
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void ceilValues() {
        //@ check Math.ceil(2.5) == 3.0;
        //@ check Math.ceil(-2.5) == -2.0;
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void rintValues() {
        //@ check Math.rint(2.5) == 2.0 && Math.rint(3.5) == 4.0 && Math.rint(-2.7) == -3.0;
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void sqrtValues() {
        //@ check Math.sqrt(4.0) == 2.0 && Double.isNaN(Math.sqrt(-1.0));
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void trigValues() {
        //@ check Math.sin(0.0) == 0.0 && Math.cos(0.0) == 1.0 && Math.tan(0.0) == 0.0;
        //@ check Double.isNaN(Math.sin(Double.POSITIVE_INFINITY)) && Double.isNaN(Math.asin(2.0)) && Double.isNaN(Math.acos(-2.0));
    }

    @org.jmlspecs.annotation.Options("--check-feasibility=none")
    public static void expLogValues() {
        //@ check Math.exp(Double.POSITIVE_INFINITY) == Double.POSITIVE_INFINITY && Math.exp(Double.NEGATIVE_INFINITY) == 0.0;
        //@ check Math.log(0.0) == Double.NEGATIVE_INFINITY && Double.isNaN(Math.log(-1.0));
    }

    public static void absDouble(double a) {
        double r = Math.abs(a);
        //@ check Double.isNaN(r) <==> Double.isNaN(a);
        //@ check !Double.isNaN(a) ==> r >= 0 && (r == a || r == -a);
    }

    public static void signumDouble(double a) {
        double r = Math.signum(a);
        //@ check a > 0 ==> r == 1;
        //@ check a < 0 ==> r == -1;
        //@ check a == 0 ==> r == 0;
    }

    public static void maxMinDouble(double a, double b) {
        double max = Math.max(a, b);
        double min = Math.min(a, b);
        //@ check Double.isNaN(max) <==> Double.isNaN(a) || Double.isNaN(b);
        //@ check Double.isNaN(min) <==> Double.isNaN(a) || Double.isNaN(b);
        //@ check !Double.isNaN(max) ==> max >= a && max >= b && (max == a || max == b);
        //@ check !Double.isNaN(min) ==> min <= a && min <= b && (min == a || min == b);
    }

    public static void absFloat(float a) {
        float r = Math.abs(a);
        //@ check Float.isNaN(r) <==> Float.isNaN(a);
        //@ check !Float.isNaN(a) ==> r >= 0 && (r == a || r == -a);
    }

    public static void signumFloat(float a) {
        float r = Math.signum(a);
        //@ check a > 0 ==> r == 1;
        //@ check a < 0 ==> r == -1;
        //@ check a == 0 ==> r == 0;
    }

    public static void maxMinFloat(float a, float b) {
        float max = Math.max(a, b);
        float min = Math.min(a, b);
        //@ check Float.isNaN(max) <==> Float.isNaN(a) || Float.isNaN(b);
        //@ check Float.isNaN(min) <==> Float.isNaN(a) || Float.isNaN(b);
        //@ check !Float.isNaN(max) ==> max >= a && max >= b && (max == a || max == b);
        //@ check !Float.isNaN(min) ==> min <= a && min <= b && (min == a || min == b);
    }

    //@ requires Double.isFinite(a);
    public static void floorBound(double a) {
        double r = Math.floor(a);
        //@ check r <= a;
    }

    //@ requires Double.isFinite(a);
    public static void ceilBound(double a) {
        double r = Math.ceil(a);
        //@ check r >= a;
    }

    //@ requires Double.isFinite(a);
    public static void sinCosRange(double a) {
        double s = Math.sin(a);
        double c = Math.cos(a);
        //@ check -1.0 <= s <= 1.0;
        //@ check -1.0 <= c <= 1.0;
    }

    //@ requires Double.isNaN(a);
    public static void nanArgument(double a) {
        //@ check Double.isNaN(Math.sin(a));
        //@ check Double.isNaN(Math.cos(a));
        //@ check Double.isNaN(Math.tan(a));
        //@ check Double.isNaN(Math.asin(a));
        //@ check Double.isNaN(Math.acos(a));
        //@ check Double.isNaN(Math.atan(a));
        //@ check Double.isNaN(Math.exp(a));
        //@ check Double.isNaN(Math.log(a));
        //@ check Double.isNaN(Math.floor(a));
        //@ check Double.isNaN(Math.ceil(a));
        //@ check Double.isNaN(Math.rint(a));
    }

    // Not so for NaN
    public static void wrong_absNaN(double a) {
        //@ check Math.abs(a) >= 0;
    }

    //@ requires !Float.isNaN(a);
    public static void wrong_absFloat(float a) {
        //@ check Math.abs(a) == a;
    }

    // Not so if b is NaN
    //@ requires !Double.isNaN(a);
    public static void wrong_maxNaN(double a, double b) {
        //@ check Math.max(a, b) >= a;
    }

    //@ requires !Double.isNaN(a);
    public static void wrong_signumZero(double a) {
        //@ check Math.signum(a) != 0;
    }

    // Not so if a is an integer
    //@ requires Double.isFinite(a);
    public static void wrong_floorStrict(double a) {
        //@ check Math.floor(a) < a;
    }

    //@ requires Double.isFinite(a);
    public static void wrong_sinRange(double a) {
        //@ check Math.sin(a) >= 0;
    }
}
