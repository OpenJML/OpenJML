import java.math.BigDecimal;
import java.math.RoundingMode;

public class TestRoundingMode {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        valueOfInt();
        wrong_valueOfInt_1();
        wrong_valueOfInt_2();
        wrong_valueOfInt_3();
        wrong_valueOfInt_4();
        legacyConstants();
        wrong_legacyConstants_1();
        wrong_legacyConstants_2();
        enumMethods();
        wrong_enumMethods_1();
        wrong_enumMethods_2();
        wrong_enumMethods_3();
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

    public static void wrong_valueOfInt_1() {
        //@ check RoundingMode.valueOf(0) != RoundingMode.UP;
    }

    public static void wrong_valueOfInt_2() {
        //@ check RoundingMode.valueOf(3) != RoundingMode.FLOOR;
    }

    public static void wrong_valueOfInt_3() {
        //@ check RoundingMode.valueOf(6) != RoundingMode.HALF_EVEN;
    }

    public static void wrong_valueOfInt_4() {
        //@ check RoundingMode.valueOf(7) != RoundingMode.UNNECESSARY;
    }

    @SuppressWarnings("deprecation")
    public static void wrong_legacyConstants_1() {
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_HALF_UP) != RoundingMode.HALF_UP;
    }

    @SuppressWarnings("deprecation")
    public static void wrong_legacyConstants_2() {
        //@ check RoundingMode.valueOf(BigDecimal.ROUND_CEILING) != RoundingMode.CEILING;
    }

    public static void wrong_enumMethods_1() {
        RoundingMode m = RoundingMode.HALF_DOWN;
        //@ check m == RoundingMode.HALF_UP;
    }

    public static void wrong_enumMethods_2() {
        RoundingMode m = RoundingMode.HALF_DOWN;
        //@ check m.ordinal() != 5;
    }

    public static void wrong_enumMethods_3() {
        RoundingMode m = RoundingMode.HALF_DOWN;
        RoundingMode[] v = RoundingMode.values();
        //@ check !(v.length == 8 && v[5] == m);
    }
}
