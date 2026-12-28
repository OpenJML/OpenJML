import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.RoundingMode;

// The arithmetic and division tests of BigDecimal, apart from TestBigDecimal because together they come close to the test time limit
// Methods that return a new object are not allowed in assertions, so results go into locals first
public class TestBigDecimalArithmetic {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        wrong_arithmetic_3();
        wrong_arithmetic_4();
        wrong_arithmetic_5();
        wrong_arithmetic_6();
        wrong_arithmetic_7();
        wrong_arithmetic_8();
        division();
        wrong_division_1();
        wrong_division_2();
        wrong_division_3();
        System.out.println("DONE");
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

    public static void wrong_arithmetic_1() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        //@ check r.scale() != 2;
    }

    public static void wrong_arithmetic_2() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        //@ check u.intValue() != 175;
    }

    public static void wrong_arithmetic_3() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        //@ check !(r.scale() == 2 && u.intValue() == 75);
    }

    public static void wrong_arithmetic_4() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        //@ check !(r.scale() == 3 && u.intValue() == 625);
    }

    public static void wrong_arithmetic_5() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        r = b.negate();
        //@ check !(r.signum() == -1 && r.scale() == 1);
    }

    public static void wrong_arithmetic_6() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        r = b.negate();
        BigDecimal r2 = r.abs();
        //@ check !r2.equals(b);
    }

    public static void wrong_arithmetic_7() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        r = b.negate();
        BigDecimal r2 = r.abs();
        r = b.pow(2);                               // 0.25
        u = r.unscaledValue();
        //@ check !(r.scale() == 2 && u.intValue() == 25);
    }

    public static void wrong_arithmetic_8() {
        BigDecimal a = BigDecimal.valueOf(125, 2);  // 1.25
        BigDecimal b = BigDecimal.valueOf(5, 1);    // 0.5
        BigDecimal r = a.add(b);                    // 1.75
        BigInteger u = r.unscaledValue();
        r = a.subtract(b);                          // 0.75
        u = r.unscaledValue();
        r = a.multiply(b);                          // 0.625
        u = r.unscaledValue();
        r = b.negate();
        BigDecimal r2 = r.abs();
        r = b.pow(2);                               // 0.25
        u = r.unscaledValue();
        r = b.plus();
        //@ check r != b;
    }

    public static void wrong_division_1() {
        BigDecimal a = BigDecimal.valueOf(7);
        BigDecimal b = BigDecimal.valueOf(2);
        BigDecimal q = a.divideToIntegralValue(b);
        BigInteger u = q.unscaledValue();
        //@ check !(q.scale() == 0 && u.intValue() == 3);
    }

    public static void wrong_division_2() {
        BigDecimal a = BigDecimal.valueOf(7);
        BigDecimal b = BigDecimal.valueOf(2);
        BigDecimal q = a.divideToIntegralValue(b);
        BigInteger u = q.unscaledValue();
        BigDecimal r = a.remainder(b);
        u = r.unscaledValue();
        //@ check !(r.scale() == 0 && u.intValue() == 1);
    }

    public static void wrong_division_3() {
        BigDecimal a = BigDecimal.valueOf(7);
        BigDecimal b = BigDecimal.valueOf(2);
        BigDecimal q = a.divideToIntegralValue(b);
        BigInteger u = q.unscaledValue();
        BigDecimal r = a.remainder(b);
        u = r.unscaledValue();
        BigDecimal x = a.divide(b, 1, RoundingMode.HALF_UP);  // 3.5
        //@ check x.scale() != 1;
    }
}
