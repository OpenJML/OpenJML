import java.time.Duration;
import java.time.temporal.ChronoUnit;

public class TestDuration {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        normalize();
        wrong_normalize();
        predicates();
        wrong_predicates();
        arithmetic();
        wrong_arithmetic();
        arithmeticNegative();
        wrong_arithmeticNegative();
        conversions();
        wrong_conversions();
        parts();
        wrong_parts();
        comparison();
        wrong_comparison();
        overflow();
        System.out.println("DONE");
    }

    public static void construct() {
        //@ check Duration.ZERO.isZero();
        Duration d = Duration.ofMinutes(3);
        //@ check d.getSeconds() == 180 && d.getNano() == 0;
        Duration e = Duration.ofDays(2);
        //@ check e.getSeconds() == 172800;
        Duration f = Duration.ofMillis(1500);
        //@ check f.getSeconds() == 1 && f.getNano() == 500_000_000;
    }

    public static void normalize() {
        Duration d = Duration.ofSeconds(3, -1);
        //@ check d.getSeconds() == 2 && d.getNano() == 999_999_999;
        Duration e = Duration.ofMillis(-1);
        //@ check e.getSeconds() == -1 && e.getNano() == 999_000_000;
        Duration f = Duration.ofNanos(-2_500_000_000L);
        //@ check f.getSeconds() == -3 && f.getNano() == 500_000_000;
    }

    public static void predicates() {
        Duration d = Duration.ofNanos(1);
        //@ check d.isPositive() && !d.isZero() && !d.isNegative();
        Duration e = Duration.ofNanos(-1);
        //@ check e.isNegative() && !e.isPositive();
        //@ check e.get(ChronoUnit.SECONDS) == -1 && e.get(ChronoUnit.NANOS) == 999_999_999;
    }

    public static void arithmetic() {
        Duration d = Duration.ofSeconds(10, 600_000_000);
        Duration e = d.plus(Duration.ofSeconds(0, 500_000_000));
        //@ check e.getSeconds() == 11 && e.getNano() == 100_000_000;
        Duration f = d.plusMillis(400);
        //@ check f.getSeconds() == 11 && f.getNano() == 0;
        Duration g = d.plusHours(1);
        //@ check g.getSeconds() == 3610;
    }

    public static void arithmeticNegative() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        //@ check e.getSeconds() == -2 && e.getNano() == 999_999_999;
        Duration f = e.negated();
        //@ check f.getSeconds() == 1 && f.getNano() == 1;
        Duration g = e.abs();
        boolean gf = g.equals(f);
        //@ check gf;
        Duration h = d.minusNanos(1);
        //@ check h.getSeconds() == 0 && h.getNano() == 999_999_999;
    }

    public static void conversions() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check d.toDays() == 1 && d.toHours() == 25 && d.toMinutes() == 1501;
        //@ check d.toMillis() == 90_061_005L;
        //@ check d.toNanos() == 90_061_005_000_000L;
        Duration e = Duration.ofNanos(-1_500_000);
        //@ check e.toMillis() == -1;
    }

    public static void parts() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check d.toDaysPart() == 1 && d.toHoursPart() == 1 && d.toMinutesPart() == 1 && d.toSecondsPart() == 1;
        //@ check d.toMillisPart() == 5 && d.toNanosPart() == 5_000_000;
    }

    public static void comparison() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        //@ check a.compareTo(b) < 0 && b.compareTo(a) > 0 && a.compareTo(a) == 0;
        boolean e = !a.equals(b) && a.equals(Duration.ofNanos(1_000_000_005L));
        //@ check e;
        boolean w = a.withNanos(7).equals(b);
        //@ check w;
        Duration w4 = a.withSeconds(4); //@ check w4.getSeconds() == 4 && w4.getNano() == 5;
    }

    public static void overflow() {
        Duration max = Duration.ofSeconds(Long.MAX_VALUE, 999_999_999);
        try {
            max.plusNanos(1);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Duration.ofDays(Long.MAX_VALUE / 1000);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Duration.ofSeconds(Long.MIN_VALUE).negated();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            max.toNanos();
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_construct() {
        //@ check !Duration.ZERO.isZero();
        Duration d = Duration.ofMinutes(3);
        //@ check !(d.getSeconds() == 180 && d.getNano() == 0);
        Duration e = Duration.ofDays(2);
        //@ check e.getSeconds() != 172800;
        Duration f = Duration.ofMillis(1500);
        //@ check !(f.getSeconds() == 1 && f.getNano() == 500_000_000);
    }

    public static void wrong_normalize() {
        Duration d = Duration.ofSeconds(3, -1);
        //@ check !(d.getSeconds() == 2 && d.getNano() == 999_999_999);
        Duration e = Duration.ofMillis(-1);
        //@ check !(e.getSeconds() == -1 && e.getNano() == 999_000_000);
        Duration f = Duration.ofNanos(-2_500_000_000L);
        //@ check !(f.getSeconds() == -3 && f.getNano() == 500_000_000);
    }

    public static void wrong_predicates() {
        Duration d = Duration.ofNanos(1);
        //@ check !(d.isPositive() && !d.isZero() && !d.isNegative());
        Duration e = Duration.ofNanos(-1);
        //@ check !(e.isNegative() && !e.isPositive());
        //@ check !(e.get(ChronoUnit.SECONDS) == -1 && e.get(ChronoUnit.NANOS) == 999_999_999);
    }

    public static void wrong_arithmetic() {
        Duration d = Duration.ofSeconds(10, 600_000_000);
        Duration e = d.plus(Duration.ofSeconds(0, 500_000_000));
        //@ check !(e.getSeconds() == 11 && e.getNano() == 100_000_000);
        Duration f = d.plusMillis(400);
        //@ check !(f.getSeconds() == 11 && f.getNano() == 0);
        Duration g = d.plusHours(1);
        //@ check g.getSeconds() != 3610;
    }

    public static void wrong_arithmeticNegative() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        //@ check !(e.getSeconds() == -2 && e.getNano() == 999_999_999);
        Duration f = e.negated();
        //@ check !(f.getSeconds() == 1 && f.getNano() == 1);
        Duration g = e.abs();
        boolean gf = g.equals(f);
        //@ check !gf;
        Duration h = d.minusNanos(1);
        //@ check !(h.getSeconds() == 0 && h.getNano() == 999_999_999);
    }

    public static void wrong_conversions() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check !(d.toDays() == 1 && d.toHours() == 25 && d.toMinutes() == 1501);
        //@ check d.toMillis() != 90_061_005L;
        //@ check d.toNanos() != 90_061_005_000_000L;
        Duration e = Duration.ofNanos(-1_500_000);
        //@ check e.toMillis() != -1;
    }

    public static void wrong_parts() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check !(d.toDaysPart() == 1 && d.toHoursPart() == 1 && d.toMinutesPart() == 1 && d.toSecondsPart() == 1);
        //@ check !(d.toMillisPart() == 5 && d.toNanosPart() == 5_000_000);
    }

    public static void wrong_comparison() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        //@ check !(a.compareTo(b) < 0 && b.compareTo(a) > 0 && a.compareTo(a) == 0);
        boolean e = !a.equals(b) && a.equals(Duration.ofNanos(1_000_000_005L));
        //@ check !e;
        boolean w = a.withNanos(7).equals(b);
        //@ check !w;
        Duration w4 = a.withSeconds(4); //@ check !(w4.getSeconds() == 4 && w4.getNano() == 5);
    }
}
