import java.time.DateTimeException;
import java.time.DayOfWeek;
import java.time.temporal.ChronoField;

public class TestDayOfWeek {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values();
        of();
        wrong_of();
        arithmetic();
        wrong_arithmetic();
        fields();
        wrong_fields();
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

    public static void wrong_values() {
        //@ check DayOfWeek.MONDAY.getValue() != 1;
        //@ check DayOfWeek.WEDNESDAY.getValue() != 3;
        //@ check DayOfWeek.SUNDAY.getValue() != 7;
    }

    public static void wrong_of() {
        DayOfWeek d = DayOfWeek.of(5);
        //@ check d != DayOfWeek.FRIDAY;
        //@ check DayOfWeek.from(d) != d;
    }

    public static void wrong_arithmetic() {
        DayOfWeek d = DayOfWeek.SATURDAY.plus(3);
        //@ check d != DayOfWeek.TUESDAY;
        DayOfWeek e = DayOfWeek.MONDAY.minus(1);
        //@ check e != DayOfWeek.SUNDAY;
        DayOfWeek f = DayOfWeek.THURSDAY.plus(-15);
        //@ check f != DayOfWeek.WEDNESDAY;
        DayOfWeek g = DayOfWeek.FRIDAY.plus(Long.MIN_VALUE);
        //@ check g != DayOfWeek.THURSDAY;
    }

    public static void wrong_fields() {
        //@ check !DayOfWeek.TUESDAY.isSupported(ChronoField.DAY_OF_WEEK);
        //@ check DayOfWeek.TUESDAY.isSupported(ChronoField.MONTH_OF_YEAR);
        //@ check DayOfWeek.TUESDAY.isSupported(null);
        //@ check DayOfWeek.TUESDAY.get(ChronoField.DAY_OF_WEEK) != 2;
        //@ check DayOfWeek.TUESDAY.getLong(ChronoField.DAY_OF_WEEK) != 2;
    }
}
