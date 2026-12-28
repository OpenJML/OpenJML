import java.time.DateTimeException;
import java.time.Instant;

public class TestInstant {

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
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        wrong_arithmetic_3();
        millis();
        wrong_millis_1();
        wrong_millis_2();
        comparison();
        wrong_comparison_1();
        wrong_comparison_2();
        limits();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check Instant.EPOCH.getEpochSecond() == 0 && Instant.EPOCH.getNano() == 0;
        //@ check Instant.MAX.getNano() == 999_999_999;
        //@ check Instant.MIN.isBefore(Instant.EPOCH) && Instant.MAX.isAfter(Instant.EPOCH);
    }

    public static void construct() {
        Instant a = Instant.ofEpochSecond(100, -1);
        //@ check a.getEpochSecond() == 99 && a.getNano() == 999_999_999;
        Instant b = Instant.ofEpochMilli(-1);
        //@ check b.getEpochSecond() == -1 && b.getNano() == 999_000_000;
        Instant c = Instant.ofEpochSecond(7);
        //@ check c.getEpochSecond() == 7 && c.getNano() == 0;
    }

    public static void arithmetic() {
        Instant a = Instant.ofEpochSecond(10, 900_000_000);
        Instant b = a.plusMillis(200);
        //@ check b.getEpochSecond() == 11 && b.getNano() == 100_000_000;
        Instant c = a.minusNanos(900_000_001);
        //@ check c.getEpochSecond() == 9 && c.getNano() == 999_999_999;
        Instant d = a.plusSeconds(-20);
        //@ check d.getEpochSecond() == -10 && d.getNano() == 900_000_000;
    }

    public static void millis() {
        Instant a = Instant.ofEpochSecond(-1, 500_000);
        //@ check a.toEpochMilli() == -1000;
        Instant b = Instant.ofEpochSecond(3, 999_999_999);
        //@ check b.toEpochMilli() == 3999;
    }

    public static void comparison() {
        Instant a = Instant.ofEpochSecond(5, 1);
        Instant b = Instant.ofEpochSecond(5, 2);
        //@ check a.compareTo(b) < 0 && a.isBefore(b) && !a.isAfter(b);
        boolean e = a.equals(Instant.ofEpochSecond(4, 1_000_000_001L)) && !a.equals(b);
        //@ check e;
    }

    public static void limits() {
        try {
            Instant.MAX.plusNanos(1);
            //@ unreachable;
        } catch (DateTimeException | ArithmeticException e) {
        }
        try {
            Instant.ofEpochSecond(Long.MAX_VALUE);
            //@ unreachable;
        } catch (DateTimeException e) {
        }
        try {
            Instant.MAX.toEpochMilli();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_constants_1() {
        //@ check !(Instant.EPOCH.getEpochSecond() == 0 && Instant.EPOCH.getNano() == 0);
    }

    public static void wrong_constants_2() {
        //@ check Instant.MAX.getNano() != 999_999_999;
    }

    public static void wrong_constants_3() {
        //@ check !(Instant.MIN.isBefore(Instant.EPOCH) && Instant.MAX.isAfter(Instant.EPOCH));
    }

    public static void wrong_construct_1() {
        Instant a = Instant.ofEpochSecond(100, -1);
        //@ check !(a.getEpochSecond() == 99 && a.getNano() == 999_999_999);
    }

    public static void wrong_construct_2() {
        Instant a = Instant.ofEpochSecond(100, -1);
        Instant b = Instant.ofEpochMilli(-1);
        //@ check !(b.getEpochSecond() == -1 && b.getNano() == 999_000_000);
    }

    public static void wrong_construct_3() {
        Instant a = Instant.ofEpochSecond(100, -1);
        Instant b = Instant.ofEpochMilli(-1);
        Instant c = Instant.ofEpochSecond(7);
        //@ check !(c.getEpochSecond() == 7 && c.getNano() == 0);
    }

    public static void wrong_arithmetic_1() {
        Instant a = Instant.ofEpochSecond(10, 900_000_000);
        Instant b = a.plusMillis(200);
        //@ check !(b.getEpochSecond() == 11 && b.getNano() == 100_000_000);
    }

    public static void wrong_arithmetic_2() {
        Instant a = Instant.ofEpochSecond(10, 900_000_000);
        Instant b = a.plusMillis(200);
        Instant c = a.minusNanos(900_000_001);
        //@ check !(c.getEpochSecond() == 9 && c.getNano() == 999_999_999);
    }

    public static void wrong_arithmetic_3() {
        Instant a = Instant.ofEpochSecond(10, 900_000_000);
        Instant b = a.plusMillis(200);
        Instant c = a.minusNanos(900_000_001);
        Instant d = a.plusSeconds(-20);
        //@ check !(d.getEpochSecond() == -10 && d.getNano() == 900_000_000);
    }

    public static void wrong_millis_1() {
        Instant a = Instant.ofEpochSecond(-1, 500_000);
        //@ check a.toEpochMilli() != -1000;
    }

    public static void wrong_millis_2() {
        Instant a = Instant.ofEpochSecond(-1, 500_000);
        Instant b = Instant.ofEpochSecond(3, 999_999_999);
        //@ check b.toEpochMilli() != 3999;
    }

    public static void wrong_comparison_1() {
        Instant a = Instant.ofEpochSecond(5, 1);
        Instant b = Instant.ofEpochSecond(5, 2);
        //@ check !(a.compareTo(b) < 0 && a.isBefore(b) && !a.isAfter(b));
    }

    public static void wrong_comparison_2() {
        Instant a = Instant.ofEpochSecond(5, 1);
        Instant b = Instant.ofEpochSecond(5, 2);
        boolean e = a.equals(Instant.ofEpochSecond(4, 1_000_000_001L)) && !a.equals(b);
        //@ check !e;
    }
}
