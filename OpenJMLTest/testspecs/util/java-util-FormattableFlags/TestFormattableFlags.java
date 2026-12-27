import java.util.FormattableFlags;

public class TestFormattableFlags {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values_1();
        wrong_values_2();
        wrong_values_3();
        wrong_values_4();
        System.out.println("DONE");
    }

    public static void values() {
        //@ check FormattableFlags.LEFT_JUSTIFY == 1;
        //@ check FormattableFlags.UPPERCASE == 2;
        //@ check FormattableFlags.ALTERNATE == 4;
        int all = FormattableFlags.LEFT_JUSTIFY | FormattableFlags.UPPERCASE | FormattableFlags.ALTERNATE;
        //@ check all == 7;
    }

    public static void wrong_values_1() {
        //@ check FormattableFlags.LEFT_JUSTIFY != 1;
    }

    public static void wrong_values_2() {
        //@ check FormattableFlags.UPPERCASE != 2;
    }

    public static void wrong_values_3() {
        //@ check FormattableFlags.ALTERNATE != 4;
    }

    public static void wrong_values_4() {
        int all = FormattableFlags.LEFT_JUSTIFY | FormattableFlags.UPPERCASE | FormattableFlags.ALTERNATE;
        //@ check all != 7;
    }
}
