import java.time.DateTimeException;
import java.time.LocalTime;

public class TestLocalTime {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        ofDay();
        wrong_ofDay_1();
        wrong_ofDay_2();
        plus();
        wrong_plus_1();
        wrong_plus_2();
        wrap();
        wrong_wrap_1();
        wrong_wrap_2();
        wrong_wrap_3();
        minus();
        wrong_minus_1();
        wrong_minus_2();
        comparison();
        wrong_comparison_1();
        wrong_comparison_2();
        exceptions();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check LocalTime.MIDNIGHT.getHour() == 0 && LocalTime.MIDNIGHT.getMinute() == 0;
        //@ check LocalTime.NOON.getHour() == 12 && LocalTime.NOON.getSecond() == 0;
        //@ check LocalTime.MAX.getHour() == 23 && LocalTime.MAX.getNano() == 999_999_999;
    }

    public static void construct() {
        LocalTime t = LocalTime.of(13, 45, 20, 7);
        //@ check t.getHour() == 13 && t.getMinute() == 45 && t.getSecond() == 20 && t.getNano() == 7;
        //@ check t.toSecondOfDay() == 13 * 3600 + 45 * 60 + 20;
        LocalTime u = LocalTime.of(9, 5);
        //@ check u.getHour() == 9 && u.getMinute() == 5 && u.getSecond() == 0;
    }

    public static void ofDay() {
        LocalTime t = LocalTime.ofSecondOfDay(3661);
        //@ check t.getHour() == 1 && t.getMinute() == 1 && t.getSecond() == 1 && t.getNano() == 0;
        LocalTime u = LocalTime.ofNanoOfDay(1_000_000_001L);
        //@ check u.getSecond() == 1 && u.getNano() == 1 && u.getHour() == 0;
    }

    public static void plus() {
        LocalTime t = LocalTime.of(10, 30);
        LocalTime u = t.plusMinutes(45);
        //@ check u.getHour() == 11 && u.getMinute() == 15;
        LocalTime v = t.plusSeconds(30);
        //@ check v.getMinute() == 30 && v.getSecond() == 30;
    }

    public static void wrap() {
        LocalTime t = LocalTime.of(22, 0);
        LocalTime u = t.plusHours(5);
        //@ check u.getHour() == 3 && u.getMinute() == 0;
        LocalTime v = t.plusHours(-23);
        //@ check v.getHour() == 23;
        LocalTime w = LocalTime.of(23, 59, 59, 999_999_999).plusNanos(1);
        //@ check w.toNanoOfDay() == 0;
    }

    public static void minus() {
        LocalTime t = LocalTime.of(0, 10);
        LocalTime u = t.minusMinutes(20);
        //@ check u.getHour() == 23 && u.getMinute() == 50;
        LocalTime v = t.minusHours(Long.MIN_VALUE);
        //@ check v.getHour() == 8 && v.getMinute() == 10; // 2^63 % 24 == 8
    }

    public static void comparison() {
        LocalTime a = LocalTime.of(8, 0);
        LocalTime b = LocalTime.of(8, 0, 0, 1);
        //@ check a.compareTo(b) == -1 && a.isBefore(b) && b.isAfter(a);
        boolean e = a.equals(LocalTime.of(8, 0, 0)) && !a.equals(b) && !a.equals("08:00");
        //@ check e;
    }

    public static void exceptions() {
        try {
            LocalTime.of(24, 0);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            LocalTime.ofSecondOfDay(86400);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
    }

    public static void wrong_constants_1() {
        //@ check !(LocalTime.MIDNIGHT.getHour() == 0 && LocalTime.MIDNIGHT.getMinute() == 0);
    }

    public static void wrong_constants_2() {
        //@ check !(LocalTime.NOON.getHour() == 12 && LocalTime.NOON.getSecond() == 0);
    }

    public static void wrong_constants_3() {
        //@ check !(LocalTime.MAX.getHour() == 23 && LocalTime.MAX.getNano() == 999_999_999);
    }

    public static void wrong_construct_1() {
        LocalTime t = LocalTime.of(13, 45, 20, 7);
        //@ check !(t.getHour() == 13 && t.getMinute() == 45 && t.getSecond() == 20 && t.getNano() == 7);
    }

    public static void wrong_construct_2() {
        LocalTime t = LocalTime.of(13, 45, 20, 7);
        //@ check !(t.toSecondOfDay() == 13 * 3600 + 45 * 60 + 20);
    }

    public static void wrong_construct_3() {
        LocalTime t = LocalTime.of(13, 45, 20, 7);
        LocalTime u = LocalTime.of(9, 5);
        //@ check !(u.getHour() == 9 && u.getMinute() == 5 && u.getSecond() == 0);
    }

    public static void wrong_ofDay_1() {
        LocalTime t = LocalTime.ofSecondOfDay(3661);
        //@ check !(t.getHour() == 1 && t.getMinute() == 1 && t.getSecond() == 1 && t.getNano() == 0);
    }

    public static void wrong_ofDay_2() {
        LocalTime t = LocalTime.ofSecondOfDay(3661);
        LocalTime u = LocalTime.ofNanoOfDay(1_000_000_001L);
        //@ check !(u.getSecond() == 1 && u.getNano() == 1 && u.getHour() == 0);
    }

    public static void wrong_plus_1() {
        LocalTime t = LocalTime.of(10, 30);
        LocalTime u = t.plusMinutes(45);
        //@ check !(u.getHour() == 11 && u.getMinute() == 15);
    }

    public static void wrong_plus_2() {
        LocalTime t = LocalTime.of(10, 30);
        LocalTime u = t.plusMinutes(45);
        LocalTime v = t.plusSeconds(30);
        //@ check !(v.getMinute() == 30 && v.getSecond() == 30);
    }

    public static void wrong_wrap_1() {
        LocalTime t = LocalTime.of(22, 0);
        LocalTime u = t.plusHours(5);
        //@ check !(u.getHour() == 3 && u.getMinute() == 0);
    }

    public static void wrong_wrap_2() {
        LocalTime t = LocalTime.of(22, 0);
        LocalTime u = t.plusHours(5);
        LocalTime v = t.plusHours(-23);
        //@ check v.getHour() != 23;
    }

    public static void wrong_wrap_3() {
        LocalTime t = LocalTime.of(22, 0);
        LocalTime u = t.plusHours(5);
        LocalTime v = t.plusHours(-23);
        LocalTime w = LocalTime.of(23, 59, 59, 999_999_999).plusNanos(1);
        //@ check w.toNanoOfDay() != 0;
    }

    public static void wrong_minus_1() {
        LocalTime t = LocalTime.of(0, 10);
        LocalTime u = t.minusMinutes(20);
        //@ check !(u.getHour() == 23 && u.getMinute() == 50);
    }

    public static void wrong_minus_2() {
        LocalTime t = LocalTime.of(0, 10);
        LocalTime u = t.minusMinutes(20);
        LocalTime v = t.minusHours(Long.MIN_VALUE);
        //@ check !(v.getHour() == 8 && v.getMinute() == 10);
    }

    public static void wrong_comparison_1() {
        LocalTime a = LocalTime.of(8, 0);
        LocalTime b = LocalTime.of(8, 0, 0, 1);
        //@ check !(a.compareTo(b) == -1 && a.isBefore(b) && b.isAfter(a));
    }

    public static void wrong_comparison_2() {
        LocalTime a = LocalTime.of(8, 0);
        LocalTime b = LocalTime.of(8, 0, 0, 1);
        boolean e = a.equals(LocalTime.of(8, 0, 0)) && !a.equals(b) && !a.equals("08:00");
        //@ check !e;
    }
}
