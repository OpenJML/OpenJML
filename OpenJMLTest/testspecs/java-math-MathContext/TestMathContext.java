import java.math.MathContext;
import java.math.RoundingMode;

public class TestMathContext {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants();
        construct();
        wrong_construct();
        equality();
        wrong_equality();
        exceptions();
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

    public static void wrong_constants() {
        //@ check MathContext.UNLIMITED.getPrecision() != 0;
        //@ check MathContext.UNLIMITED.getRoundingMode() != RoundingMode.HALF_UP;
        //@ check MathContext.DECIMAL32.getPrecision() != 7;
        //@ check MathContext.DECIMAL64.getPrecision() != 16;
        //@ check MathContext.DECIMAL128.getPrecision() != 34;
        //@ check MathContext.DECIMAL128.getRoundingMode() != RoundingMode.HALF_EVEN;
    }

    public static void wrong_construct() {
        MathContext a = new MathContext(5);
        //@ check !(a.getPrecision() == 5 && a.getRoundingMode() == RoundingMode.HALF_UP);
        MathContext b = new MathContext(3, RoundingMode.FLOOR);
        //@ check !(b.getPrecision() == 3 && b.getRoundingMode() == RoundingMode.FLOOR);
        MathContext c = new MathContext("precision=7 roundingMode=HALF_EVEN");
        //@ check !(c.getPrecision() >= 0);
    }

    public static void wrong_equality() {
        MathContext a = new MathContext(7, RoundingMode.HALF_EVEN);
        //@ check !a.equals(MathContext.DECIMAL32);
        MathContext b = new MathContext(7);
        //@ check b.equals(MathContext.DECIMAL32);
        //@ check !(!a.equals("precision=7"));
        //@ check a.hashCode() != MathContext.DECIMAL32.hashCode();
    }
}
