import java.time.DateTimeException;
import java.time.Month;
import java.time.temporal.ChronoField;

public class TestMonth {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values_1();
        wrong_values_2();
        wrong_values_3();
        wrong_values_4();
        wrong_values_5();
        wrong_values_6();
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        wrong_arithmetic_3();
        lengths();
        wrong_lengths_1();
        wrong_lengths_2();
        wrong_lengths_3();
        wrong_lengths_4();
        wrong_lengths_5();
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

    public static void wrong_values_1() {
        //@ check Month.JANUARY.getValue() != 1;
    }

    public static void wrong_values_2() {
        //@ check Month.DECEMBER.getValue() != 12;
    }

    public static void wrong_values_3() {
        Month m = Month.of(6);
        //@ check m != Month.JUNE;
    }

    public static void wrong_values_4() {
        Month m = Month.of(6);
        //@ check Month.from(m) != m;
    }

    public static void wrong_values_5() {
        Month m = Month.of(6);
        //@ check m.get(ChronoField.MONTH_OF_YEAR) != 6;
    }

    public static void wrong_values_6() {
        Month m = Month.of(6);
        //@ check !(m.isSupported(ChronoField.MONTH_OF_YEAR) && !m.isSupported(ChronoField.DAY_OF_WEEK));
    }

    public static void wrong_arithmetic_1() {
        Month m = Month.NOVEMBER.plus(3);
        //@ check m != Month.FEBRUARY;
    }

    public static void wrong_arithmetic_2() {
        Month m = Month.NOVEMBER.plus(3);
        Month n = Month.MARCH.minus(14);
        //@ check n != Month.JANUARY;
    }

    public static void wrong_arithmetic_3() {
        Month m = Month.NOVEMBER.plus(3);
        Month n = Month.MARCH.minus(14);
        Month q = Month.AUGUST.firstMonthOfQuarter();
        //@ check q != Month.JULY;
    }

    public static void wrong_lengths_1() {
        //@ check !(Month.FEBRUARY.length(true) == 29 && Month.FEBRUARY.length(false) == 28);
    }

    public static void wrong_lengths_2() {
        //@ check !(Month.APRIL.length(true) == 30 && Month.JULY.length(false) == 31);
    }

    public static void wrong_lengths_3() {
        //@ check !(Month.FEBRUARY.minLength() == 28 && Month.FEBRUARY.maxLength() == 29);
    }

    public static void wrong_lengths_4() {
        //@ check !(Month.MARCH.firstDayOfYear(false) == 60 && Month.MARCH.firstDayOfYear(true) == 61);
    }

    public static void wrong_lengths_5() {
        //@ check Month.DECEMBER.firstDayOfYear(true) != 336;
    }
}
