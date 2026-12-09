import java.math.BigInteger;

// Methods that return a new BigInteger are not allowed in assertions, so results go into locals first
public class TestBigInteger {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants();
        arithmetic();
        wrong_arithmetic();
        division();
        wrong_division();
        powAndSqrt();
        wrong_powAndSqrt();
        gcd();
        wrong_gcd();
        modular();
        wrong_modular();
        shifts();
        wrong_shifts();
        bits();
        wrong_bits();
        comparison();
        wrong_comparison();
        exact();
        wrong_exact();
        exceptions();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check BigInteger.ZERO.signum() == 0;
        //@ check BigInteger.ONE.intValue() == 1;
        //@ check BigInteger.TWO.intValue() == 2;
        //@ check BigInteger.TEN.longValue() == 10L;
        BigInteger a = BigInteger.valueOf(-5);
        //@ check a.signum() == -1;
        //@ check a.intValue() == -5;
    }

    public static void arithmetic() {
        BigInteger a = BigInteger.valueOf(7);
        BigInteger b = BigInteger.valueOf(-3);
        BigInteger r = a.add(b);
        //@ check r.intValue() == 4;
        r = a.subtract(b);
        //@ check r.intValue() == 10;
        r = a.multiply(b);
        //@ check r.intValue() == -21;
        r = a.parallelMultiply(b);
        //@ check r.intValue() == -21;
        r = b.negate();
        //@ check r.intValue() == 3;
        r = b.abs();
        //@ check r.intValue() == 3;
        r = a.abs();
        //@ check r == a;
        BigInteger max = BigInteger.valueOf(Long.MAX_VALUE);
        BigInteger big = max.add(BigInteger.ONE);
        //@ check big.signum() == 1;
        //@ check big.compareTo(max) == 1;
    }

    public static void division() {
        BigInteger a = BigInteger.valueOf(-7);
        BigInteger b = BigInteger.valueOf(2);
        // Truncation toward zero
        BigInteger q = a.divide(b);
        //@ check q.intValue() == -3;
        BigInteger r = a.remainder(b);
        //@ check r.intValue() == -1;
        BigInteger[] qr = a.divideAndRemainder(b);
        //@ check qr[0].intValue() == -3 && qr[1].intValue() == -1;
        // mod is non-negative
        BigInteger m = a.mod(b);
        //@ check m.intValue() == 1;
    }

    public static void powAndSqrt() {
        BigInteger three = BigInteger.valueOf(3);
        BigInteger p = three.pow(0);
        //@ check p.equals(BigInteger.ONE);
        p = three.pow(4);
        //@ check p.intValue() == 81;
        p = BigInteger.valueOf(-2).pow(3);
        //@ check p.intValue() == -8;
        BigInteger seventeen = BigInteger.valueOf(17);
        BigInteger s = seventeen.sqrt();
        //@ check s.intValue() == 4;
        BigInteger[] sr = seventeen.sqrtAndRemainder();
        //@ check sr[0].intValue() == 4 && sr[1].intValue() == 1;
    }

    public static void gcd() {
        BigInteger g = BigInteger.valueOf(12).gcd(BigInteger.ZERO);
        //@ check g.intValue() == 12;
        g = BigInteger.ZERO.gcd(BigInteger.valueOf(-5));
        //@ check g.intValue() == 5;
        BigInteger twelve = BigInteger.valueOf(12);
        g = twelve.gcd(BigInteger.valueOf(18));
        //@ check g.signum() == 1;
        BigInteger r = twelve.remainder(g);
        //@ check r.signum() == 0;
    }

    public static void modular() {
        BigInteger m = BigInteger.valueOf(7);
        BigInteger three = BigInteger.valueOf(3);
        BigInteger r = three.modPow(BigInteger.ZERO, m);
        //@ check r.intValue() == 1;
        r = three.modPow(BigInteger.valueOf(5), m);
        //@ check 0 <= r.intValue() && r.intValue() < 7;
        BigInteger inv = three.modInverse(m);
        //@ check inv.intValue() == 5;
    }

    public static void shifts() {
        BigInteger a = BigInteger.valueOf(-5);
        BigInteger r = a.shiftLeft(2);
        //@ check r.intValue() == -20;
        // Floor division
        r = a.shiftRight(1);
        //@ check r.intValue() == -3;
        r = a.shiftLeft(-1);
        //@ check r.intValue() == -3;
        r = BigInteger.valueOf(5).shiftRight(1);
        //@ check r.intValue() == 2;
        r = a.not();
        //@ check r.intValue() == 4;
    }

    public static void bits() {
        BigInteger five = BigInteger.valueOf(5);
        //@ check five.testBit(0) && !five.testBit(1) && five.testBit(2);
        BigInteger r = five.setBit(1);
        //@ check r.intValue() == 7;
        r = five.clearBit(0);
        //@ check r.intValue() == 4;
        r = five.flipBit(3);
        //@ check r.intValue() == 13;
        //@ check five.getLowestSetBit() == 0;
        //@ check BigInteger.ZERO.getLowestSetBit() == -1;
        //@ check five.bitLength() == 3;
        //@ check BigInteger.ZERO.bitLength() == 0;
    }

    public static void comparison() {
        BigInteger a = BigInteger.valueOf(2);
        BigInteger b = BigInteger.valueOf(9);
        //@ check a.compareTo(b) == -1 && b.compareTo(a) == 1 && a.compareTo(a) == 0;
        BigInteger r = a.min(b);
        //@ check r.equals(a);
        r = a.max(b);
        //@ check r.equals(b);
        //@ check !a.equals(b) && !a.equals("2") && !a.equals(null);
        //@ check a.equals(BigInteger.TWO);
        //@ check BigInteger.ONE.isProbablePrime(0);
        //@ check !BigInteger.ONE.isProbablePrime(10);
    }

    public static void exact() {
        BigInteger a = BigInteger.valueOf(-128);
        //@ check a.byteValueExact() == -128;
        a = BigInteger.valueOf(300);
        //@ check a.shortValueExact() == 300;
        a = BigInteger.valueOf(Integer.MIN_VALUE);
        //@ check a.intValueExact() == Integer.MIN_VALUE;
        a = BigInteger.valueOf(Long.MAX_VALUE);
        //@ check a.longValueExact() == Long.MAX_VALUE;
    }

    public static void exceptions() {
        try {
            BigInteger.ONE.divide(BigInteger.ZERO);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.valueOf(128).byteValueExact();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.valueOf(Long.MAX_VALUE).add(BigInteger.ONE).longValueExact();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.TEN.pow(-1);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.ONE.mod(BigInteger.ZERO);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.valueOf(-4).sqrt();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            BigInteger.ONE.testBit(-1);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_constants() {
        //@ check BigInteger.ZERO.signum() != 0;
        //@ check BigInteger.ONE.intValue() != 1;
        //@ check BigInteger.TWO.intValue() != 2;
        //@ check BigInteger.TEN.longValue() != 10L;
        BigInteger a = BigInteger.valueOf(-5);
        //@ check a.signum() != -1;
        //@ check a.intValue() != -5;
    }

    public static void wrong_arithmetic() {
        BigInteger a = BigInteger.valueOf(7);
        BigInteger b = BigInteger.valueOf(-3);
        BigInteger r = a.add(b);
        //@ check r.intValue() != 4;
        r = a.subtract(b);
        //@ check r.intValue() != 10;
        r = a.multiply(b);
        //@ check r.intValue() != -21;
        r = a.parallelMultiply(b);
        //@ check r.intValue() != -21;
        r = b.negate();
        //@ check r.intValue() != 3;
        r = b.abs();
        //@ check r.intValue() != 3;
        r = a.abs();
        //@ check r != a;
        BigInteger max = BigInteger.valueOf(Long.MAX_VALUE);
        BigInteger big = max.add(BigInteger.ONE);
        //@ check big.signum() != 1;
        //@ check big.compareTo(max) != 1;
    }

    public static void wrong_division() {
        BigInteger a = BigInteger.valueOf(-7);
        BigInteger b = BigInteger.valueOf(2);
        // Truncation toward zero
        BigInteger q = a.divide(b);
        //@ check q.intValue() != -3;
        BigInteger r = a.remainder(b);
        //@ check r.intValue() != -1;
        BigInteger[] qr = a.divideAndRemainder(b);
        //@ check !(qr[0].intValue() == -3 && qr[1].intValue() == -1);
        // mod is non-negative
        BigInteger m = a.mod(b);
        //@ check m.intValue() != 1;
    }

    public static void wrong_powAndSqrt() {
        BigInteger three = BigInteger.valueOf(3);
        BigInteger p = three.pow(0);
        //@ check !p.equals(BigInteger.ONE);
        p = three.pow(4);
        //@ check p.intValue() != 81;
        p = BigInteger.valueOf(-2).pow(3);
        //@ check p.intValue() != -8;
        BigInteger seventeen = BigInteger.valueOf(17);
        BigInteger s = seventeen.sqrt();
        //@ check s.intValue() != 4;
        BigInteger[] sr = seventeen.sqrtAndRemainder();
        //@ check !(sr[0].intValue() == 4 && sr[1].intValue() == 1);
    }

    public static void wrong_gcd() {
        BigInteger g = BigInteger.valueOf(12).gcd(BigInteger.ZERO);
        //@ check g.intValue() != 12;
        g = BigInteger.ZERO.gcd(BigInteger.valueOf(-5));
        //@ check g.intValue() != 5;
        BigInteger twelve = BigInteger.valueOf(12);
        g = twelve.gcd(BigInteger.valueOf(18));
        //@ check g.signum() != 1;
        BigInteger r = twelve.remainder(g);
        //@ check r.signum() != 0;
    }

    public static void wrong_modular() {
        BigInteger m = BigInteger.valueOf(7);
        BigInteger three = BigInteger.valueOf(3);
        BigInteger r = three.modPow(BigInteger.ZERO, m);
        //@ check r.intValue() != 1;
        r = three.modPow(BigInteger.valueOf(5), m);
        //@ check !(0 <= r.intValue() && r.intValue() < 7);
        BigInteger inv = three.modInverse(m);
        //@ check inv.intValue() != 5;
    }

    public static void wrong_shifts() {
        BigInteger a = BigInteger.valueOf(-5);
        BigInteger r = a.shiftLeft(2);
        //@ check r.intValue() != -20;
        // Floor division
        r = a.shiftRight(1);
        //@ check r.intValue() != -3;
        r = a.shiftLeft(-1);
        //@ check r.intValue() != -3;
        r = BigInteger.valueOf(5).shiftRight(1);
        //@ check r.intValue() != 2;
        r = a.not();
        //@ check r.intValue() != 4;
    }

    public static void wrong_bits() {
        BigInteger five = BigInteger.valueOf(5);
        //@ check !(five.testBit(0) && !five.testBit(1) && five.testBit(2));
        BigInteger r = five.setBit(1);
        //@ check r.intValue() != 7;
        r = five.clearBit(0);
        //@ check r.intValue() != 4;
        r = five.flipBit(3);
        //@ check r.intValue() != 13;
        //@ check five.getLowestSetBit() != 0;
        //@ check BigInteger.ZERO.getLowestSetBit() != -1;
        //@ check five.bitLength() != 3;
        //@ check BigInteger.ZERO.bitLength() != 0;
    }

    public static void wrong_comparison() {
        BigInteger a = BigInteger.valueOf(2);
        BigInteger b = BigInteger.valueOf(9);
        //@ check !(a.compareTo(b) == -1 && b.compareTo(a) == 1 && a.compareTo(a) == 0);
        BigInteger r = a.min(b);
        //@ check !r.equals(a);
        r = a.max(b);
        //@ check !r.equals(b);
        //@ check !(!a.equals(b) && !a.equals("2") && !a.equals(null));
        //@ check !a.equals(BigInteger.TWO);
        //@ check !BigInteger.ONE.isProbablePrime(0);
        //@ check BigInteger.ONE.isProbablePrime(10);
    }

    public static void wrong_exact() {
        BigInteger a = BigInteger.valueOf(-128);
        //@ check a.byteValueExact() != -128;
        a = BigInteger.valueOf(300);
        //@ check a.shortValueExact() != 300;
        a = BigInteger.valueOf(Integer.MIN_VALUE);
        //@ check a.intValueExact() != Integer.MIN_VALUE;
        a = BigInteger.valueOf(Long.MAX_VALUE);
        //@ check a.longValueExact() != Long.MAX_VALUE;
    }
}
