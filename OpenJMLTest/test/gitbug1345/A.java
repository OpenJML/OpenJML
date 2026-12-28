// \real and \bigint values converted to float or double (#1345)
public class A {
    public static void real() {
        //@ ghost \real rr = 2.5;
        //@ check (double)rr == 2.5;
        //@ check (float)rr == 2.5f;
    }

    public static void bigint() {
        //@ ghost \bigint g = 3;
        //@ check (float)g == 3.0f;
        //@ check (double)g == 3.0;
    }

    public static void zero() {
        //@ ghost \bigint g = 0;
        //@ check (double)g == 0.0 && 1 / (double)g > 0;
    }

    // 0.1 is not a float: the cast rounds
    public static void rounded() {
        //@ ghost \real rr = 0.1;
        //@ check (float)rr == 0.1f;
        //@ check (double)rr == 0.1;
    }

    //@ requires 2.0 <= x && x <= 3.0;
    //@ model public static void range(\real x) { check 2.0 <= (double)x && (double)x <= 3.0; }

    //@ requires Double.isFinite(d) && Float.isFinite(f);
    public static void roundTrip(double d, float f) {
        //@ check (double)(\real)d == d;
        //@ check (float)(\real)f == f;
    }

    public static void integral(int i, long k) {
        //@ check (double)(\bigint)i == (double)i;
        //@ check (float)(\bigint)k == (float)k;
    }

    public static void badReal() {
        //@ ghost \real rr = 2.5;
        //@ check (double)rr == 3.5; // ERROR
    }

    public static void badBigint() {
        //@ ghost \bigint g = 3;
        //@ check (float)g == 4.0f; // ERROR
    }

    // the cast of a negative zero's \real value is positive zero
    public static void badZero() {
        //@ ghost \real rr = -0.0;
        //@ check 1 / (double)rr < 0; // ERROR
    }

    // rounding may make different values equal
    //@ requires x < y;
    //@ model public static void badStrict(\real x, \real y) { check (double)x < (double)y; } // ERROR
}
