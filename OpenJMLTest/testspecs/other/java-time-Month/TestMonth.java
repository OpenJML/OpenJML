import java.time.DateTimeException;
import java.time.Month;
import java.time.temporal.ChronoField;

public class TestMonth {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values();
        arithmetic();
        wrong_arithmetic();
        lengths();
        wrong_lengths();
        exceptions();
        System.out.println("DONE");
    }

    public static void values() {
        //@ check Month.JANUARY.getValue() == 1;
        //@ check Month.DECEMBER.getValue() == 12;
        Month m = Month.of(6);
        //@ check m == Month.JUNE;
        //@ check Month.from(m) == m;
        //@ check m.get(ChronoField.MONTH_OF_YEAR) == 6;
        //@ check m.isSupported(ChronoField.MONTH_OF_YEAR) && !m.isSupported(ChronoField.DAY_OF_WEEK);
    }

    public static void arithmetic() {
        Month m = Month.NOVEMBER.plus(3);
        //@ check m == Month.FEBRUARY;
        Month n = Month.MARCH.minus(14);
        //@ check n == Month.JANUARY;
        Month q = Month.AUGUST.firstMonthOfQuarter();
        //@ check q == Month.JULY;
    }

    public static void lengths() {
        //@ check Month.FEBRUARY.length(true) == 29 && Month.FEBRUARY.length(false) == 28;
        //@ check Month.APRIL.length(true) == 30 && Month.JULY.length(false) == 31;
        //@ check Month.FEBRUARY.minLength() == 28 && Month.FEBRUARY.maxLength() == 29;
        //@ check Month.MARCH.firstDayOfYear(false) == 60 && Month.MARCH.firstDayOfYear(true) == 61;
        //@ check Month.DECEMBER.firstDayOfYear(true) == 336;
    }

    public static void exceptions() {
        try {
            Month.of(13);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
    }

    public static void wrong_values() {
        //@ check Month.JANUARY.getValue() != 1;
        //@ check Month.DECEMBER.getValue() != 12;
        Month m = Month.of(6);
        //@ check m != Month.JUNE;
        //@ check Month.from(m) != m;
        //@ check m.get(ChronoField.MONTH_OF_YEAR) != 6;
        //@ check !(m.isSupported(ChronoField.MONTH_OF_YEAR) && !m.isSupported(ChronoField.DAY_OF_WEEK));
    }

    public static void wrong_arithmetic() {
        Month m = Month.NOVEMBER.plus(3);
        //@ check m != Month.FEBRUARY;
        Month n = Month.MARCH.minus(14);
        //@ check n != Month.JANUARY;
        Month q = Month.AUGUST.firstMonthOfQuarter();
        //@ check q != Month.JULY;
    }

    public static void wrong_lengths() {
        //@ check !(Month.FEBRUARY.length(true) == 29 && Month.FEBRUARY.length(false) == 28);
        //@ check !(Month.APRIL.length(true) == 30 && Month.JULY.length(false) == 31);
        //@ check !(Month.FEBRUARY.minLength() == 28 && Month.FEBRUARY.maxLength() == 29);
        //@ check !(Month.MARCH.firstDayOfYear(false) == 60 && Month.MARCH.firstDayOfYear(true) == 61);
        //@ check Month.DECEMBER.firstDayOfYear(true) != 336;
    }
}
