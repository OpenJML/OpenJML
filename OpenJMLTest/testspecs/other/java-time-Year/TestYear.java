import java.time.DateTimeException;
import java.time.Year;

public class TestYear {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        leap();
        wrong_leap_1();
        wrong_leap_2();
        wrong_leap_3();
        construct();
        wrong_construct_1();
        wrong_construct_2();
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        comparison();
        wrong_comparison_1();
        wrong_comparison_2();
        limits();
        System.out.println("DONE");
    }

    public static void leap() {
        //@ check Year.isLeap(2024) && !Year.isLeap(2023);
        //@ check !Year.isLeap(1900) && Year.isLeap(2000);
        //@ check Year.isLeap(-4) && !Year.isLeap(-1);
    }

    public static void construct() {
        Year y = Year.of(2024);
        //@ check y.getValue() == 2024 && y.isLeap() && y.length() == 366;
        Year z = Year.of(2100);
        //@ check !z.isLeap() && z.length() == 365;
    }

    public static void arithmetic() {
        Year y = Year.of(2000);
        Year z = y.plusYears(24);
        //@ check z.getValue() == 2024;
        Year w = y.minusYears(2001);
        //@ check w.getValue() == -1;
    }

    public static void comparison() {
        Year a = Year.of(1999);
        Year b = Year.of(2000);
        //@ check a.compareTo(b) == -1 && a.isBefore(b) && b.isAfter(a);
        // equals and hashCode are called in Java code, not in specs
        boolean e = a.equals(Year.of(1999)) && !a.equals(b);
        int h = a.hashCode();
        //@ check e && h == 1999;
    }

    public static void limits() {
        try {
            Year.of(Year.MAX_VALUE + 1);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        Year y = Year.of(Year.MAX_VALUE);
        try {
            y.plusYears(1);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            y.minusYears(Long.MIN_VALUE);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
    }

    public static void wrong_leap_1() {
        //@ check !(Year.isLeap(2024) && !Year.isLeap(2023));
    }

    public static void wrong_leap_2() {
        //@ check !(!Year.isLeap(1900) && Year.isLeap(2000));
    }

    public static void wrong_leap_3() {
        //@ check !(Year.isLeap(-4) && !Year.isLeap(-1));
    }

    public static void wrong_construct_1() {
        Year y = Year.of(2024);
        //@ check !(y.getValue() == 2024 && y.isLeap() && y.length() == 366);
    }

    public static void wrong_construct_2() {
        Year y = Year.of(2024);
        Year z = Year.of(2100);
        //@ check !(!z.isLeap() && z.length() == 365);
    }

    public static void wrong_arithmetic_1() {
        Year y = Year.of(2000);
        Year z = y.plusYears(24);
        //@ check z.getValue() != 2024;
    }

    public static void wrong_arithmetic_2() {
        Year y = Year.of(2000);
        Year z = y.plusYears(24);
        Year w = y.minusYears(2001);
        //@ check w.getValue() != -1;
    }

    public static void wrong_comparison_1() {
        Year a = Year.of(1999);
        Year b = Year.of(2000);
        //@ check !(a.compareTo(b) == -1 && a.isBefore(b) && b.isAfter(a));
    }

    public static void wrong_comparison_2() {
        Year a = Year.of(1999);
        Year b = Year.of(2000);
        boolean e = a.equals(Year.of(1999)) && !a.equals(b);
        int h = a.hashCode();
        //@ check !(e && h == 1999);
    }
}
