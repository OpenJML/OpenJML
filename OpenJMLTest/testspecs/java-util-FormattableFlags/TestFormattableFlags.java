import java.util.FormattableFlags;

public class TestFormattableFlags {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values();
        System.out.println("DONE");
    }

    public static void values() {
        //@ check FormattableFlags.LEFT_JUSTIFY == 1;
        //@ check FormattableFlags.UPPERCASE == 2;
        //@ check FormattableFlags.ALTERNATE == 4;
        int all = FormattableFlags.LEFT_JUSTIFY | FormattableFlags.UPPERCASE | FormattableFlags.ALTERNATE;
        //@ check all == 7;
    }

    public static void wrong_values() {
        //@ check FormattableFlags.LEFT_JUSTIFY != 1;
        //@ check FormattableFlags.UPPERCASE != 2;
        //@ check FormattableFlags.ALTERNATE != 4;
        int all = FormattableFlags.LEFT_JUSTIFY | FormattableFlags.UPPERCASE | FormattableFlags.ALTERNATE;
        //@ check all != 7;
    }
}
