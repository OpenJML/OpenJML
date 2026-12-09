import java.math.BigDecimal;
import java.math.RoundingMode;

public class TestRoundingMode {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        valueOfInt();
        wrong_valueOfInt();
        legacyConstants();
        wrong_legacyConstants();
        enumMethods();
        wrong_enumMethods();
        badValue();
        System.out.println("DONE");
    }

    public static void valueOfInt() {
        //@ check RoundingMode.valueOf(0) == RoundingMode.UP;
        //@ check RoundingMode.valueOf(3) == RoundingMode.FLOOR;
        //@ check RoundingMode.valueOf(6) == RoundingMode.HALF_EVEN;
        //@ check RoundingMode.valueOf(7) == RoundingMode.UNNECESSARY;
    }

    @SuppressWarnings("deprecation")
    public static void legacyConstants() {
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_HALF_UP) == RoundingMode.HALF_UP;
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_CEILING) == RoundingMode.CEILING;
    }

    public static void enumMethods() {
        RoundingMode m = RoundingMode.HALF_DOWN;
        //@ check m != RoundingMode.HALF_UP;
        //@ check m.ordinal() == 5;
        RoundingMode[] v = RoundingMode.values();
        //@ check v.length == 8 && v[5] == m;
    }

    public static void badValue() {
        try {
            RoundingMode.valueOf(8);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            RoundingMode.valueOf(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_valueOfInt() {
        //@ check RoundingMode.valueOf(0) != RoundingMode.UP;
        //@ check RoundingMode.valueOf(3) != RoundingMode.FLOOR;
        //@ check RoundingMode.valueOf(6) != RoundingMode.HALF_EVEN;
        //@ check RoundingMode.valueOf(7) != RoundingMode.UNNECESSARY;
    }

    @SuppressWarnings("deprecation")
    public static void wrong_legacyConstants() {
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_HALF_UP) != RoundingMode.HALF_UP;
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_CEILING) != RoundingMode.CEILING;
    }

    public static void wrong_enumMethods() {
        RoundingMode m = RoundingMode.HALF_DOWN;
        //@ check m == RoundingMode.HALF_UP;
        //@ check m.ordinal() != 5;
        RoundingMode[] v = RoundingMode.values();
        //@ check !(v.length == 8 && v[5] == m);
    }
}
