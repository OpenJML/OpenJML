import java.math.*;

// Method argument conversions (#1298), as in javac's loose invocation context: each line passes x to a
// method of each parameter type; its comment lists the parameter types that are allowed. Unlike an
// assignment, a constant argument does not narrow. The overload lines show that a widening (strict phase)
// is chosen before boxing or unboxing, and that the most specific applicable method is chosen; the result
// type shows which method is called.
public class Args {
    //@ model pure static boolean a_b(byte x) { return true; }
    //@ model pure static boolean a_ch(char x) { return true; }
    //@ model pure static boolean a_i(int x) { return true; }
    //@ model pure static boolean a_l(long x) { return true; }
    //@ model pure static boolean a_f(float x) { return true; }
    //@ model pure static boolean a_d(double x) { return true; }
    //@ model pure static boolean a_I(Integer x) { return true; }
    //@ model pure static boolean a_D(Double x) { return true; }
    //@ model pure static boolean a_g(\bigint x) { return true; }
    //@ model pure static boolean a_r(\real x) { return true; }
    //@ model pure static boolean a_B(BigInteger x) { return true; }
    //@ model pure static boolean a_E(BigDecimal x) { return true; }
    //@ model pure static boolean a_o(Object x) { return true; }
    //@ model pure static boolean a_c(boolean x) { return true; }
    //@ model pure static boolean a_s(short x) { return true; }
    //@ model pure static int[] p1(Integer x) { return null; }
    //@ model pure static long[] p1(long x) { return null; }
    //@ model pure static int[] p2(Integer x) { return null; }
    //@ model pure static \bigint[] p2(\bigint x) { return null; }
    //@ model pure static long[] p3(long x) { return null; }
    //@ model pure static \real[] p3(\real x) { return null; }
    //@ model pure static double[] p4(double x) { return null; }
    //@ model pure static \bigint[] p4(\bigint x) { return null; }
    //@ model pure static Object[] p5(BigInteger x) { return null; }
    //@ model pure static \real[] p5(\real x) { return null; }
    //@ model static void from_byte(byte b) { a_b(b); a_ch(b); a_i(b); a_l(b); a_f(b); a_d(b); a_I(b); a_D(b); a_g(b); a_r(b); a_B(b); a_E(b); a_o(b); a_c(b); } // OK: byte int long float double \bigint \real Object
    //@ model static void from_char(char ch) { a_b(ch); a_ch(ch); a_i(ch); a_l(ch); a_f(ch); a_d(ch); a_I(ch); a_D(ch); a_g(ch); a_r(ch); a_B(ch); a_E(ch); a_o(ch); a_c(ch); } // OK: char int long float double \bigint \real Object
    //@ model static void from_int(int i) { a_b(i); a_ch(i); a_i(i); a_l(i); a_f(i); a_d(i); a_I(i); a_D(i); a_g(i); a_r(i); a_B(i); a_E(i); a_o(i); a_c(i); } // OK: int long float double Integer \bigint \real Object
    //@ model static void from_long(long l) { a_b(l); a_ch(l); a_i(l); a_l(l); a_f(l); a_d(l); a_I(l); a_D(l); a_g(l); a_r(l); a_B(l); a_E(l); a_o(l); a_c(l); } // OK: long float double \bigint \real Object
    //@ model static void from_float(float f) { a_b(f); a_ch(f); a_i(f); a_l(f); a_f(f); a_d(f); a_I(f); a_D(f); a_g(f); a_r(f); a_B(f); a_E(f); a_o(f); a_c(f); } // OK: float double \real Object
    //@ model static void from_double(double d) { a_b(d); a_ch(d); a_i(d); a_l(d); a_f(d); a_d(d); a_I(d); a_D(d); a_g(d); a_r(d); a_B(d); a_E(d); a_o(d); a_c(d); } // OK: double Double \real Object
    //@ model static void from_Integer(Integer I) { a_b(I); a_ch(I); a_i(I); a_l(I); a_f(I); a_d(I); a_I(I); a_D(I); a_g(I); a_r(I); a_B(I); a_E(I); a_o(I); a_c(I); } // OK: int long float double Integer \bigint \real Object
    //@ model static void from_Double(Double D) { a_b(D); a_ch(D); a_i(D); a_l(D); a_f(D); a_d(D); a_I(D); a_D(D); a_g(D); a_r(D); a_B(D); a_E(D); a_o(D); a_c(D); } // OK: double Double \real Object
    //@ model static void from_bigint(\bigint g) { a_b(g); a_ch(g); a_i(g); a_l(g); a_f(g); a_d(g); a_I(g); a_D(g); a_g(g); a_r(g); a_B(g); a_E(g); a_o(g); a_c(g); } // OK: \bigint \real BigInteger Object
    //@ model static void from_real(\real r) { a_b(r); a_ch(r); a_i(r); a_l(r); a_f(r); a_d(r); a_I(r); a_D(r); a_g(r); a_r(r); a_B(r); a_E(r); a_o(r); a_c(r); } // OK: \real
    //@ model static void from_BigInteger(BigInteger B) { a_b(B); a_ch(B); a_i(B); a_l(B); a_f(B); a_d(B); a_I(B); a_D(B); a_g(B); a_r(B); a_B(B); a_E(B); a_o(B); a_c(B); } // OK: \bigint \real BigInteger Object
    //@ model static void from_BigDecimal(BigDecimal E) { a_b(E); a_ch(E); a_i(E); a_l(E); a_f(E); a_d(E); a_I(E); a_D(E); a_g(E); a_r(E); a_B(E); a_E(E); a_o(E); a_c(E); } // OK: \real BigDecimal Object
    //@ model static void from_Object(Object o) { a_b(o); a_ch(o); a_i(o); a_l(o); a_f(o); a_d(o); a_I(o); a_D(o); a_g(o); a_r(o); a_B(o); a_E(o); a_o(o); a_c(o); } // OK: Object
    //@ model static void from_boolean(boolean c) { a_b(c); a_ch(c); a_i(c); a_l(c); a_f(c); a_d(c); a_I(c); a_D(c); a_g(c); a_r(c); a_B(c); a_E(c); a_o(c); a_c(c); } // OK: Object boolean
    //@ model static void constants() { a_b(5); a_s(5); a_ch(5); a_g(5); a_r(2.5); a_B(5); } // errors: 5 to byte, short, char; 5 to BigInteger
    //@ model static void overloads(int i, Integer I, \bigint g, BigInteger B) { long[] q1 = p1(i); int[] q2 = p1(I); \bigint[] q3 = p2(i); int[] q4 = p2(I); long[] q5 = p3(i); var q6 = p4(i); Object[] q7 = p5(B); \real[] q8 = p5(g); } // error: p4(i) is ambiguous, as double and \bigint are unrelated
}
