import java.time.Duration;
import java.time.temporal.ChronoUnit;

public class TestDuration {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        normalize();
        wrong_normalize_1();
        wrong_normalize_2();
        wrong_normalize_3();
        predicates();
        wrong_predicates_1();
        wrong_predicates_2();
        wrong_predicates_3();
        arithmetic();
        wrong_arithmetic_1();
        wrong_arithmetic_2();
        wrong_arithmetic_3();
        arithmeticNegative();
        wrong_arithmeticNegative_1();
        wrong_arithmeticNegative_2();
        wrong_arithmeticNegative_3();
        wrong_arithmeticNegative_4();
        conversions();
        wrong_conversions_1();
        wrong_conversions_2();
        wrong_conversions_3();
        wrong_conversions_4();
        parts();
        wrong_parts_1();
        wrong_parts_2();
        comparison();
        wrong_comparison_1();
        wrong_comparison_2();
        wrong_comparison_3();
        wrong_comparison_4();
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

    public static void wrong_construct_1() {
        //@ check !Duration.ZERO.isZero();
    }

    public static void wrong_construct_2() {
        Duration d = Duration.ofMinutes(3);
        //@ check !(d.getSeconds() == 180 && d.getNano() == 0);
    }

    public static void wrong_construct_3() {
        Duration d = Duration.ofMinutes(3);
        Duration e = Duration.ofDays(2);
        //@ check e.getSeconds() != 172800;
    }

    public static void wrong_construct_4() {
        Duration d = Duration.ofMinutes(3);
        Duration e = Duration.ofDays(2);
        Duration f = Duration.ofMillis(1500);
        //@ check !(f.getSeconds() == 1 && f.getNano() == 500_000_000);
    }

    public static void wrong_normalize_1() {
        Duration d = Duration.ofSeconds(3, -1);
        //@ check !(d.getSeconds() == 2 && d.getNano() == 999_999_999);
    }

    public static void wrong_normalize_2() {
        Duration d = Duration.ofSeconds(3, -1);
        Duration e = Duration.ofMillis(-1);
        //@ check !(e.getSeconds() == -1 && e.getNano() == 999_000_000);
    }

    public static void wrong_normalize_3() {
        Duration d = Duration.ofSeconds(3, -1);
        Duration e = Duration.ofMillis(-1);
        Duration f = Duration.ofNanos(-2_500_000_000L);
        //@ check !(f.getSeconds() == -3 && f.getNano() == 500_000_000);
    }

    public static void wrong_predicates_1() {
        Duration d = Duration.ofNanos(1);
        //@ check !(d.isPositive() && !d.isZero() && !d.isNegative());
    }

    public static void wrong_predicates_2() {
        Duration d = Duration.ofNanos(1);
        Duration e = Duration.ofNanos(-1);
        //@ check !(e.isNegative() && !e.isPositive());
    }

    public static void wrong_predicates_3() {
        Duration d = Duration.ofNanos(1);
        Duration e = Duration.ofNanos(-1);
        //@ check !(e.get(ChronoUnit.SECONDS) == -1 && e.get(ChronoUnit.NANOS) == 999_999_999);
    }

    public static void wrong_arithmetic_1() {
        Duration d = Duration.ofSeconds(10, 600_000_000);
        Duration e = d.plus(Duration.ofSeconds(0, 500_000_000));
        //@ check !(e.getSeconds() == 11 && e.getNano() == 100_000_000);
    }

    public static void wrong_arithmetic_2() {
        Duration d = Duration.ofSeconds(10, 600_000_000);
        Duration e = d.plus(Duration.ofSeconds(0, 500_000_000));
        Duration f = d.plusMillis(400);
        //@ check !(f.getSeconds() == 11 && f.getNano() == 0);
    }

    public static void wrong_arithmetic_3() {
        Duration d = Duration.ofSeconds(10, 600_000_000);
        Duration e = d.plus(Duration.ofSeconds(0, 500_000_000));
        Duration f = d.plusMillis(400);
        Duration g = d.plusHours(1);
        //@ check g.getSeconds() != 3610;
    }

    public static void wrong_arithmeticNegative_1() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        //@ check !(e.getSeconds() == -2 && e.getNano() == 999_999_999);
    }

    public static void wrong_arithmeticNegative_2() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        Duration f = e.negated();
        //@ check !(f.getSeconds() == 1 && f.getNano() == 1);
    }

    public static void wrong_arithmeticNegative_3() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        Duration f = e.negated();
        Duration g = e.abs();
        boolean gf = g.equals(f);
        //@ check !gf;
    }

    public static void wrong_arithmeticNegative_4() {
        Duration d = Duration.ofSeconds(1);
        Duration e = d.minus(Duration.ofSeconds(2, 1));
        Duration f = e.negated();
        Duration g = e.abs();
        boolean gf = g.equals(f);
        Duration h = d.minusNanos(1);
        //@ check !(h.getSeconds() == 0 && h.getNano() == 999_999_999);
    }

    public static void wrong_conversions_1() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check !(d.toDays() == 1 && d.toHours() == 25 && d.toMinutes() == 1501);
    }

    public static void wrong_conversions_2() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check d.toMillis() != 90_061_005L;
    }

    public static void wrong_conversions_3() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check d.toNanos() != 90_061_005_000_000L;
    }

    public static void wrong_conversions_4() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        Duration e = Duration.ofNanos(-1_500_000);
        //@ check e.toMillis() != -1;
    }

    public static void wrong_parts_1() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check !(d.toDaysPart() == 1 && d.toHoursPart() == 1 && d.toMinutesPart() == 1 && d.toSecondsPart() == 1);
    }

    public static void wrong_parts_2() {
        Duration d = Duration.ofSeconds(90061, 5_000_000);
        //@ check !(d.toMillisPart() == 5 && d.toNanosPart() == 5_000_000);
    }

    public static void wrong_comparison_1() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        //@ check !(a.compareTo(b) < 0 && b.compareTo(a) > 0 && a.compareTo(a) == 0);
    }

    public static void wrong_comparison_2() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        boolean e = !a.equals(b) && a.equals(Duration.ofNanos(1_000_000_005L));
        //@ check !e;
    }

    public static void wrong_comparison_3() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        boolean e = !a.equals(b) && a.equals(Duration.ofNanos(1_000_000_005L));
        boolean w = a.withNanos(7).equals(b);
        //@ check !w;
    }

    public static void wrong_comparison_4() {
        Duration a = Duration.ofSeconds(1, 5);
        Duration b = Duration.ofSeconds(1, 7);
        boolean e = !a.equals(b) && a.equals(Duration.ofNanos(1_000_000_005L));
        boolean w = a.withNanos(7).equals(b);
        Duration w4 = a.withSeconds(4);
        //@ check !(w4.getSeconds() == 4 && w4.getNano() == 5);
    }
}
