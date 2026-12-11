import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.RoundingMode;

// Methods that return a new object are not allowed in assertions, so results go into locals first
public class TestBigDecimal {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants();
        construct();
        wrong_construct();
        arithmetic();
        wrong_arithmetic();
        scales();
        wrong_scales();
        movePoint();
        wrong_movePoint();
        strip();
        wrong_strip();
        comparison();
        wrong_comparison();
        conversions();
        wrong_conversions();
        division();
        wrong_division();
        exceptions();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check BigDecimal.ZERO.signum() == 0 && BigDecimal.ZERO.scale() == 0;
        //@ check BigDecimal.ONE.intValue() == 1;
        //@ check BigDecimal.TEN.longValue() == 10L;
    }

    public static void construct() {
        BigDecimal a = BigDecimal.valueOf(1234, 2);  // 12.34
        //@ check a.scale() == 2;
        BigInteger u = a.unscaledValue();
        //@ check u.intValue() == 1234;
        //@ check a.precision() == 4;
        BigDecimal b = new BigDecimal(BigInteger.valueOf(-5), 1);  // -0.5
        //@ check b.signum() == -1 && b.scale() == 1;
        BigDecimal c = new BigDecimal(7);
        //@ check c.scale() == 0 && c.intValue() == 7;
        BigDecimal d = new BigDecimal(0.5);
        BigDecimal half = BigDecimal.valueOf(5, 1);
        //@ check d.compareTo(half) == 0;
    }

    public static void arithmetic() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        //@ check r.scale() == 2;
        BigInteger u = r.unscaledValue();
        //@ check u.intValue() == 175;
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        //@ check r.scale() == 2 && u.intValue() == 75;
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        //@ check r.scale() == 3 && u.intValue() == 625;
        r = b.negate();
        //@ check r.signum() == -1 && r.scale() == 1;
        BigDecimal r2 = r.abs();
        //@ check r2.equals(b);
        r = b.pow(2);                               // 0.25
        u = r.unscaledValue();
        //@ check r.scale() == 2 && u.intValue() == 25;
        r = b.plus();
        //@ check r == b;
    }

    public static void scales() {
        BigDecimal a = BigDecimal.valueOf(15, 1);   // 1.5
        BigDecimal r = a.setScale(3);               // 1.500
        BigInteger u = r.unscaledValue();
        //@ check r.scale() == 3 && u.intValue() == 1500;
        r = a.setScale(0, RoundingMode.DOWN);       // 1
        u = r.unscaledValue();
        //@ check r.scale() == 0 && u.intValue() == 1;
    }

    public static void movePoint() {
        BigDecimal a = BigDecimal.valueOf(15, 1);   // 1.5
        BigDecimal r = a.movePointLeft(2);          // 0.015
        BigInteger u = r.unscaledValue();
        //@ check r.scale() == 3 && u.intValue() == 15;
        r = a.movePointRight(3);                    // 1500
        u = r.unscaledValue();
        //@ check r.scale() == 0 && u.intValue() == 1500;
        r = a.scaleByPowerOfTen(2);                 // 15E+1
        u = r.unscaledValue();
        //@ check r.scale() == -1 && u.intValue() == 15;
        r = a.ulp();
        u = r.unscaledValue();
        //@ check r.scale() == 1 && u.intValue() == 1;
    }

    public static void strip() {
        BigDecimal a = BigDecimal.valueOf(1500, 3);  // 1.500
        BigDecimal s = a.stripTrailingZeros();       // 1.5
        //@ check s.compareTo(a) == 0;
    }

    public static void comparison() {
        BigDecimal a = BigDecimal.valueOf(20, 1);   // 2.0
        BigDecimal b = BigDecimal.valueOf(2);       // 2
        // equal values, different scales
        //@ check a.compareTo(b) == 0;
        //@ check !a.equals(b);
        BigDecimal a2 = BigDecimal.valueOf(20, 1);
        //@ check a.equals(a2);
        //@ check !a.equals("2.0") && !a.equals(null);
        BigDecimal c = BigDecimal.valueOf(-1);
        //@ check c.compareTo(a) == -1 && a.compareTo(c) == 1;
        BigDecimal m = a.min(c);
        //@ check m == c;
        m = a.max(c);
        //@ check m == a;
    }

    public static void conversions() {
        BigDecimal a = BigDecimal.valueOf(-275, 2);  // -2.75
        BigInteger i = a.toBigInteger();
        //@ check i.intValue() == -2;
        //@ check a.intValue() == -2;
        BigDecimal b = BigDecimal.valueOf(300, 1);   // 30.0
        i = b.toBigIntegerExact();
        //@ check i.intValue() == 30;
        //@ check b.intValueExact() == 30;
        //@ check b.longValueExact() == 30L;
        //@ check b.byteValueExact() == 30;
    }

    public static void division() {
        BigDecimal a = BigDecimal.valueOf(7);
        BigDecimal b = BigDecimal.valueOf(2);
        BigDecimal q = a.divideToIntegralValue(b);
        BigInteger u = q.unscaledValue();
        //@ check q.scale() == 0 && u.intValue() == 3;
        BigDecimal r = a.remainder(b);
        u = r.unscaledValue();
        //@ check r.scale() == 0 && u.intValue() == 1;
        BigDecimal x = a.divide(b, 1, RoundingMode.HALF_UP);  // 3.5
        //@ check x.scale() == 1;
    }

    // One method per exception case: together in one method, the feasibility check's VC is too hard for the solver
    public static void exceptions() {
        divideByZero();
        setScaleInexact();
        intValueExactInexact();
        negativePow();
        nanArgument();
    }

    public static void divideByZero() {
        try {
            BigDecimal.ONE.divide(BigDecimal.ZERO);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void setScaleInexact() {
        try {
            BigDecimal.valueOf(15, 1).setScale(0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void intValueExactInexact() {
        try {
            BigDecimal.valueOf(15, 1).intValueExact();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void negativePow() {
        try {
            BigDecimal.ONE.pow(-1);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void nanArgument() {
        try {
            new BigDecimal(Double.NaN);
            //@ unreachable;
        } catch (NumberFormatException e) {
        }
    }

    public static void wrong_constants() {
        //@ check !(BigDecimal.ZERO.signum() == 0 && BigDecimal.ZERO.scale() == 0);
        //@ check BigDecimal.ONE.intValue() != 1;
        //@ check BigDecimal.TEN.longValue() != 10L;
    }

    public static void wrong_construct() {
        BigDecimal a = BigDecimal.valueOf(1234, 2);  // 12.34
        //@ check a.scale() != 2;
        BigInteger u = a.unscaledValue();
        //@ check u.intValue() != 1234;
        //@ check a.precision() != 4;
        BigDecimal b = new BigDecimal(BigInteger.valueOf(-5), 1);  // -0.5
        //@ check !(b.signum() == -1 && b.scale() == 1);
        BigDecimal c = new BigDecimal(7);
        //@ check !(c.scale() == 0 && c.intValue() == 7);
        BigDecimal d = new BigDecimal(0.5);
        BigDecimal half = BigDecimal.valueOf(5, 1);
        //@ check d.compareTo(half) != 0;
    }

    public static void wrong_arithmetic() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        //@ check r.scale() != 2;
        BigInteger u = r.unscaledValue();
        //@ check u.intValue() != 175;
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        //@ check !(r.scale() == 2 && u.intValue() == 75);
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        //@ check !(r.scale() == 3 && u.intValue() == 625);
        r = b.negate();
        //@ check !(r.signum() == -1 && r.scale() == 1);
        BigDecimal r2 = r.abs();
        //@ check !r2.equals(b);
        r = b.pow(2);                               // 0.25
        u = r.unscaledValue();
        //@ check !(r.scale() == 2 && u.intValue() == 25);
        r = b.plus();
        //@ check r != b;
    }

    public static void wrong_scales() {
        BigDecimal a = BigDecimal.valueOf(15, 1);   // 1.5
        BigDecimal r = a.setScale(3);               // 1.500
        BigInteger u = r.unscaledValue();
        //@ check !(r.scale() == 3 && u.intValue() == 1500);
        r = a.setScale(0, RoundingMode.DOWN);       // 1
        u = r.unscaledValue();
        //@ check !(r.scale() == 0 && u.intValue() == 1);
    }

    public static void wrong_movePoint() {
        BigDecimal a = BigDecimal.valueOf(15, 1);   // 1.5
        BigDecimal r = a.movePointLeft(2);          // 0.015
        BigInteger u = r.unscaledValue();
        //@ check !(r.scale() == 3 && u.intValue() == 15);
        r = a.movePointRight(3);                    // 1500
        u = r.unscaledValue();
        //@ check !(r.scale() == 0 && u.intValue() == 1500);
        r = a.scaleByPowerOfTen(2);                 // 15E+1
        u = r.unscaledValue();
        //@ check !(r.scale() == -1 && u.intValue() == 15);
        r = a.ulp();
        u = r.unscaledValue();
        //@ check !(r.scale() == 1 && u.intValue() == 1);
    }

    public static void wrong_strip() {
        BigDecimal a = BigDecimal.valueOf(1500, 3);  // 1.500
        BigDecimal s = a.stripTrailingZeros();       // 1.5
        //@ check s.compareTo(a) != 0;
    }

    public static void wrong_comparison() {
        BigDecimal a = BigDecimal.valueOf(20, 1);   // 2.0
        BigDecimal b = BigDecimal.valueOf(2);       // 2
        // equal values, different scales
        //@ check a.compareTo(b) != 0;
        //@ check a.equals(b);
        BigDecimal a2 = BigDecimal.valueOf(20, 1);
        //@ check !a.equals(a2);
        //@ check !(!a.equals("2.0") && !a.equals(null));
        BigDecimal c = BigDecimal.valueOf(-1);
        //@ check !(c.compareTo(a) == -1 && a.compareTo(c) == 1);
        BigDecimal m = a.min(c);
        //@ check m != c;
        m = a.max(c);
        //@ check m != a;
    }

    public static void wrong_conversions() {
        BigDecimal a = BigDecimal.valueOf(-275, 2);  // -2.75
        BigInteger i = a.toBigInteger();
        //@ check i.intValue() != -2;
        //@ check a.intValue() != -2;
        BigDecimal b = BigDecimal.valueOf(300, 1);   // 30.0
        i = b.toBigIntegerExact();
        //@ check i.intValue() != 30;
        //@ check b.intValueExact() != 30;
        //@ check b.longValueExact() != 30L;
        //@ check b.byteValueExact() != 30;
    }

    public static void wrong_division() {
        BigDecimal a = BigDecimal.valueOf(7);
        BigDecimal b = BigDecimal.valueOf(2);
        BigDecimal q = a.divideToIntegralValue(b);
        BigInteger u = q.unscaledValue();
        //@ check !(q.scale() == 0 && u.intValue() == 3);
        BigDecimal r = a.remainder(b);
        u = r.unscaledValue();
        //@ check !(r.scale() == 0 && u.intValue() == 1);
        BigDecimal x = a.divide(b, 1, RoundingMode.HALF_UP);  // 3.5
        //@ check x.scale() != 1;
    }
}
