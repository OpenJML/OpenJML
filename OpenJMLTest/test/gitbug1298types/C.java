import java.math.*;

// Implicit (assignment) and explicit (cast) conversions among numeric primitives, wrappers, \bigint, \real,
// BigInteger and BigDecimal, following javac's rules (#1298). Each line converts x to each of the nine types;
// its comment lists the targets that are allowed. Every other conversion is an error.
public class C {
    //@ model static void from_int(int x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: int long double Integer \bigint \real
    //@ model static void from_long(long x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: long double \bigint \real
    //@ model static void from_double(double x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: double Double \real
    //@ model static void from_Integer(Integer x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: int long double Integer \bigint \real
    //@ model static void from_Double(Double x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: double Double \real
    //@ model static void from_bigint(\bigint x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: \bigint \real
    //@ model static void from_real(\real x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: \real
    //@ model static void from_BigInteger(BigInteger x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: \bigint \real BigInteger
    //@ model static void from_BigDecimal(BigDecimal x) { int a = x; long b = x; double c = x; Integer d = x; Double e = x; \bigint f = x; \real g = x; BigInteger h = x; BigDecimal i = x; } // OK: BigDecimal
    //@ model static void cast_int(int x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double Integer \bigint \real
    //@ model static void cast_long(long x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double \bigint \real
    //@ model static void cast_double(double x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double Double \bigint \real
    //@ model static void cast_Integer(Integer x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double Integer \bigint \real
    //@ model static void cast_Double(Double x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: double Double \real
    //@ model static void cast_bigint(\bigint x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double \bigint \real
    //@ model static void cast_real(\real x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: int long double \bigint \real
    //@ model static void cast_BigInteger(BigInteger x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: \bigint \real BigInteger
    //@ model static void cast_BigDecimal(BigDecimal x) { int a = (int)x; long b = (long)x; double c = (double)x; Integer d = (Integer)x; Double e = (Double)x; \bigint f = (\bigint)x; \real g = (\real)x; BigInteger h = (BigInteger)x; BigDecimal i = (BigDecimal)x; } // OK: BigDecimal
}
