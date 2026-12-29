import java.math.BigInteger;
import java.math.BigDecimal;

// Conversions among \bigint, \real, Java primitives, wrappers and BigInteger follow javac's rules (#1298)
public class A {
    //@ public normal_behavior
    //@   ensures \result == x;
    //@ pure helper
    public static int idInt(int x) { return x; }

    //@ normal_behavior
    //@   ensures \result == x;
    //@ model pure static \bigint z(\bigint x) { return x; }
    //@ normal_behavior
    //@   ensures \result == x;
    //@ model pure static \real r(\real x) { return x; }

    // overloads: the most specific applicable method is chosen, as for long and double; the result type shows which
    //@ model pure static boolean f(\bigint x) { return true; }
    //@ model pure static String f(\real x) { return ""; }
    //@ model pure static boolean h(long x) { return true; }
    //@ model pure static String h(\bigint x) { return ""; }

    // boxed and BigInteger arguments, binary operators and conditionals
    //@ requires i != null && d != null && bi != null;
    //@ requires i == 5 && d == 2.5 && k == 7 && c == 'a' && bi.equals(BigInteger.TEN) && Double.isFinite(dd);
    public static void boxed(Integer i, Double d, BigInteger bi, int k, char c, double dd, boolean b) {
        //@ check z(i) == 5;
        //@ check r(d) == 2.5;
        //@ check r(i) == 5;
        //@ check z(bi) == 10;
        //@ check r(bi) == 10;
        //@ check z(k) == 7 && r(k) == 7 && z(c) == 97;
        //@ ghost \bigint g = 3;
        //@ ghost \real rr = 1.5;
        //@ check g + i == 8 && i + g == 8 && g < i && i > g && g != i;
        //@ check rr * d == 3.75 && d * rr == 3.75 && rr < d;
        //@ check rr + i == 6.5 && g + d == 5.5;
        //@ check g + bi == 13 && bi * g == 30;
        //@ ghost \real s1 = g + dd;
        //@ ghost \real s2 = b ? rr : d;
        //@ ghost \bigint s3 = b ? i : g;
        //@ ghost \real s4 = b ? g : d;
        //@ check s2 == (b ? 1.5 : 2.5) && s3 == (b ? 5 : 3) && s4 == (b ? 3 : 2.5);
        //@ ghost boolean o1 = f(i), o2 = f(k), o3 = f(bi), o4 = h(k), o5 = h(i);
        //@ ghost String o6 = f(d), o7 = f(dd), o8 = h(g);
    }

    // explicit casts: any numeric type to and from \bigint and \real
    //@ requires d != null && d == -2.7;
    public static void casts(Double d) {
        //@ ghost \bigint g = 3;
        //@ ghost \real rr = 2.5;
        //@ check (long)rr == 2 && (int)g == 3 && (char)g == 3;
        //@ check (\bigint)2.7 == 2 && (\bigint)-2.7 == -2 && (\bigint)(double)d == -2 && (\real)d == -2.7;
        //@ check (\bigint)rr == 2 && (\real)g == 3 && (\bigint)idInt(9) == 9;
    }

    // explicit casts of \bigint and \real to floating point, which ESC could not prove before #1345
    // (see also gitbug1345)
    public static void castsToFloating() {
        //@ ghost \bigint g = 3;
        //@ ghost \real rr = 2.5;
        //@ check (float)g == 3.0f && (double)g == 3.0 && (double)rr == 2.5;
    }

    // an argument unboxed from null is undefined
    public static void nullArg(/*@ nullable */ Integer i) {
        //@ ghost \bigint v = z(i); // ERROR: null unbox
    }

    // a NaN or infinite value has no \real or \bigint value
    public static void nonFinite(double dd) {
        //@ ghost \real s = dd; // ERROR: not finite
    }
    public static void nonFiniteCast(double dd) {
        //@ ghost \bigint s = (\bigint)dd; // ERROR: not finite
    }
    public static void nonFiniteArg(Double d) {
        //@ check r(d) == 0 || true; // ERROR: not finite
    }

    // a shift has the type of its promoted left operand, as for a long distance; checked only by RAC, since ESC
    // fails on \bigint values in bit-vector arithmetic (#1131)
    //@ requires k == 1 && j == 1;
    public static void shifts(int k, long j) {
        //@ ghost \bigint g = 65;
        //@ ghost int s1 = k << g;
        //@ ghost long s2 = j << g;
        //@ ghost \bigint s3 = g << 2;
        //@ check s1 == 2 && s2 == 2 && s3 == 260;
        //@ ghost \bigint h = 1;
        //@ set s1 <<= h;
        //@ check s1 == 4;
    }

    // in JML, BigInteger and BigDecimal unbox to \bigint and \real in every operator; \bigint boxes to BigInteger
    //@ requires B != null && E != null && B == 10 && E == 2.5 && i == 7;
    public static void bigNumbers(BigInteger B, BigDecimal E, int i, boolean c) {
        //@ check B + i == 17 && !(B < i) && B == 10 && 10 == B && -B == -10 && ~B == -11;
        //@ check E + 1 == 3.5 && E * B == 25 && (\real)E == 2.5 && E < B;
        //@ ghost \bigint g = c ? B : 1;
        //@ check g == (c ? 10 : 1);
        //@ ghost BigInteger b2 = g;
        //@ check b2 == g;
        //@ ghost Object ob = g;
        //@ check (\bigint)ob == g;
        //@ ghost BigInteger b3 = B;
        //@ set b3 += 1;
        //@ check b3 == 11;
        //@ set b3++;
        //@ check b3 == 12;
        //@ ghost int k = i;
        //@ set k += B;
        //@ check k == 17;
    }
    public static void nullBigNumber(/*@ nullable */ BigInteger B) {
        //@ ghost \bigint v = B + 1; // ERROR: null unbox
    }
    public static void objectCast(Object o) {
        //@ ghost \bigint v = (\bigint)o; // ERROR: o may not be a BigInteger
    }

    public static void main(String... args) {
        boxed(5, 2.5, BigInteger.TEN, 7, 'a', 0.5, true);
        boxed(5, 2.5, BigInteger.TEN, 7, 'a', 0.5, false);
        casts(-2.7);
        castsToFloating();
        try { nullArg(null); } catch (Error e) {}
        try { nonFinite(Double.NaN); } catch (Error e) {}
        try { nonFiniteCast(Double.POSITIVE_INFINITY); } catch (Error e) {}
        nonFiniteArg(Double.NEGATIVE_INFINITY);
        shifts(1, 1);
        bigNumbers(BigInteger.TEN, BigDecimal.valueOf(25, 1), 7, true);
        bigNumbers(BigInteger.TEN, BigDecimal.valueOf(25, 1), 7, false);
        try { nullBigNumber(null); } catch (Error e) {}
        objectCast(BigInteger.ONE); // RAC does not report a bad cast in JML (it throws, as on dev-21)
    }
}
