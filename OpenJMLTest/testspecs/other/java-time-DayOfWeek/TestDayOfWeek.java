import java.time.DateTimeException;
import java.time.DayOfWeek;
import java.time.temporal.ChronoField;

public class TestDayOfWeek {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values_1();
        wrong_values_2();
        wrong_values_3();
        of();
        wrong_of_1();
        wrong_of_2();
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        wrong_arithmetic_3();
        wrong_arithmetic_4();
        fields();
        wrong_fields_1();
        wrong_fields_2();
        wrong_fields_3();
        wrong_fields_4();
        wrong_fields_5();
        exceptions();
        System.out.println("DONE");
    }

    public static void values() {
        //@ check DayOfWeek.MONDAY.getValue() == 1;
        //@ check DayOfWeek.WEDNESDAY.getValue() == 3;
        //@ check DayOfWeek.SUNDAY.getValue() == 7;
    }

    public static void of() {
        DayOfWeek d = DayOfWeek.of(5);
        //@ check d == DayOfWeek.FRIDAY;
        //@ check DayOfWeek.from(d) == d;
    }

    public static void arithmetic() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        //@ check d == DayOfWeek.TUESDAY;
        DayOfWeek e = DayOfWeek.MONDAY.minus(1);
        //@ check e == DayOfWeek.SUNDAY;
        DayOfWeek f = DayOfWeek.THURSDAY.plus(-15);
        //@ check f == DayOfWeek.WEDNESDAY;
        DayOfWeek g = DayOfWeek.FRIDAY.plus(Long.MIN_VALUE);
        //@ check g == DayOfWeek.THURSDAY; // Long.MIN_VALUE % 7 == -1
    }

    public static void fields() {
        //@ check DayOfWeek.TUESDAY.isSupported(ChronoField.DAY_OF_WEEK);
        //@ check !DayOfWeek.TUESDAY.isSupported(ChronoField.MONTH_OF_YEAR);
        //@ check !DayOfWeek.TUESDAY.isSupported(null);
        //@ check DayOfWeek.TUESDAY.get(ChronoField.DAY_OF_WEEK) == 2;
        //@ check DayOfWeek.TUESDAY.getLong(ChronoField.DAY_OF_WEEK) == 2;
    }

    public static void exceptions() {
        try {
            DayOfWeek.of(0);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            DayOfWeek.of(8);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
    }

    public static void wrong_values_1() {
        //@ check DayOfWeek.MONDAY.getValue() != 1;
    }

    public static void wrong_values_2() {
        //@ check DayOfWeek.WEDNESDAY.getValue() != 3;
    }

    public static void wrong_values_3() {
        //@ check DayOfWeek.SUNDAY.getValue() != 7;
    }

    public static void wrong_of_1() {
        DayOfWeek d = DayOfWeek.of(5);
        //@ check d != DayOfWeek.FRIDAY;
    }

    public static void wrong_of_2() {
        DayOfWeek d = DayOfWeek.of(5);
        //@ check DayOfWeek.from(d) != d;
    }

    public static void wrong_arithmetic_1() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        //@ check d != DayOfWeek.TUESDAY;
    }

    public static void wrong_arithmetic_2() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        DayOfWeek e = DayOfWeek.MONDAY.minus(1);
        //@ check e != DayOfWeek.SUNDAY;
    }

    public static void wrong_arithmetic_3() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        DayOfWeek e = DayOfWeek.MONDAY.minus(1);
        DayOfWeek f = DayOfWeek.THURSDAY.plus(-15);
        //@ check f != DayOfWeek.WEDNESDAY;
    }

    public static void wrong_arithmetic_4() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        DayOfWeek e = DayOfWeek.MONDAY.minus(1);
        DayOfWeek f = DayOfWeek.THURSDAY.plus(-15);
        DayOfWeek g = DayOfWeek.FRIDAY.plus(Long.MIN_VALUE);
        //@ check g != DayOfWeek.THURSDAY;
    }

    public static void wrong_fields_1() {
        //@ check !DayOfWeek.TUESDAY.isSupported(ChronoField.DAY_OF_WEEK);
    }

    public static void wrong_fields_2() {
        //@ check DayOfWeek.TUESDAY.isSupported(ChronoField.MONTH_OF_YEAR);
    }

    public static void wrong_fields_3() {
        //@ check DayOfWeek.TUESDAY.isSupported(null);
    }

    public static void wrong_fields_4() {
        //@ check DayOfWeek.TUESDAY.get(ChronoField.DAY_OF_WEEK) != 2;
    }

    public static void wrong_fields_5() {
        //@ check DayOfWeek.TUESDAY.getLong(ChronoField.DAY_OF_WEEK) != 2;
    }
}
