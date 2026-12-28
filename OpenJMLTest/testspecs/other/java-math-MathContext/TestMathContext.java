import java.math.MathContext;
import java.math.RoundingMode;

public class TestMathContext {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        wrong_constants_4();
        wrong_constants_5();
        wrong_constants_6();
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
        exceptions();
        wrong_hashCode();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check MathContext.UNLIMITED.getPrecision() == 0;
        //@ check MathContext.UNLIMITED.getRoundingMode() == RoundingMode.HALF_UP;
        //@ check MathContext.DECIMAL32.getPrecision() == 7;
        //@ check MathContext.DECIMAL64.getPrecision() == 16;
        //@ check MathContext.DECIMAL128.getPrecision() == 34;
        //@ check MathContext.DECIMAL128.getRoundingMode() == RoundingMode.HALF_EVEN;
    }

    public static void construct() {
        MathContext a = new MathContext(5);
        //@ check a.getPrecision() == 5 && a.getRoundingMode() == RoundingMode.HALF_UP;
        MathContext b = new MathContext(3, RoundingMode.FLOOR);
        //@ check b.getPrecision() == 3 && b.getRoundingMode() == RoundingMode.FLOOR;
        MathContext c = new MathContext("precision=7 roundingMode=HALF_EVEN");
        //@ check c.getPrecision() >= 0;
    }

    public static void equality() {
        MathContext a = new MathContext(7, RoundingMode.HALF_EVEN);
        //@ check a.equals(MathContext.DECIMAL32);
        MathContext b = new MathContext(7);
        //@ check !b.equals(MathContext.DECIMAL32);
        //@ check !a.equals("precision=7");
        //@ check a.hashCode() == MathContext.DECIMAL32.hashCode();
    }

    public static void exceptions() {
        try {
            new MathContext(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new MathContext(2, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            new MathContext("bad");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_constants_1() {
        //@ check MathContext.UNLIMITED.getPrecision() != 0;
    }

    public static void wrong_constants_2() {
        //@ check MathContext.UNLIMITED.getRoundingMode() != RoundingMode.HALF_UP;
    }

    public static void wrong_constants_3() {
        //@ check MathContext.DECIMAL32.getPrecision() != 7;
    }

    public static void wrong_constants_4() {
        //@ check MathContext.DECIMAL64.getPrecision() != 16;
    }

    public static void wrong_constants_5() {
        //@ check MathContext.DECIMAL128.getPrecision() != 34;
    }

    public static void wrong_constants_6() {
        //@ check MathContext.DECIMAL128.getRoundingMode() != RoundingMode.HALF_EVEN;
    }

    public static void wrong_construct_1() {
        MathContext a = new MathContext(5);
        //@ check !(a.getPrecision() == 5 && a.getRoundingMode() == RoundingMode.HALF_UP);
    }

    public static void wrong_construct_2() {
        MathContext b = new MathContext(3, RoundingMode.FLOOR);
        //@ check !(b.getPrecision() == 3 && b.getRoundingMode() == RoundingMode.FLOOR);
    }

    public static void wrong_construct_3() {
        MathContext c = new MathContext("precision=7 roundingMode=HALF_EVEN");
        //@ check !(c.getPrecision() >= 0);
    }

    public static void wrong_equality_1() {
        MathContext a = new MathContext(7, RoundingMode.HALF_EVEN);
        //@ check !a.equals(MathContext.DECIMAL32);
    }

    public static void wrong_equality_2() {
        MathContext b = new MathContext(7);
        //@ check b.equals(MathContext.DECIMAL32);
    }

    public static void wrong_equality_3() {
        MathContext a = new MathContext(7, RoundingMode.HALF_EVEN);
        //@ check !(!a.equals("precision=7"));
    }

    public static void wrong_equality_4() {
        MathContext a = new MathContext(7, RoundingMode.HALF_EVEN);
        //@ check a.hashCode() != MathContext.DECIMAL32.hashCode();
    }

    // The hash code may wrap, so it need not equal the unbounded sum (#1359)
    public static void wrong_hashCode() {
        MathContext m = MathContext.DECIMAL32;
        int h = m.hashCode();
        //-RAC@ check h == m.getRoundingMode().hashCode() * (\bigint)59 + m.getPrecision();
    }
}
