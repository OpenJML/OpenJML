import java.time.Duration;
import java.time.temporal.ChronoUnit;

// Tests of the methods with a TemporalUnit argument, and of getUnits, parse and toString
public class TestDurationUnits {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        of();
        plusUnit();
        minusUnit();
        symbolic(3L);
        truncated();
        units();
        text();
        estimated();
        overflow();
        wrong_of();
        wrong_minus();
        wrong_truncated();
        System.out.println("DONE");
    }

    public static void of() {
        Duration d = Duration.of(3, ChronoUnit.HOURS);
        //@ check d.getSeconds() == 10800 && d.getNano() == 0;
        d = Duration.of(2, ChronoUnit.DAYS);
        //@ check d.getSeconds() == 172800 && d.getNano() == 0;
        d = Duration.of(1500, ChronoUnit.MILLIS);
        //@ check d.getSeconds() == 1 && d.getNano() == 500000000;
    }

    public static void plusUnit() {
        Duration d = Duration.ofSeconds(10).plus(2, ChronoUnit.MINUTES);
        //@ check d.getSeconds() == 130 && d.getNano() == 0;
        d = Duration.ofSeconds(10).plus(7, ChronoUnit.MICROS);
        //@ check d.getSeconds() == 10 && d.getNano() == 7000;
    }

    public static void minusUnit() {
        Duration d = Duration.ofSeconds(100000).minus(1, ChronoUnit.HALF_DAYS);
        //@ check d.getSeconds() == 56800 && d.getNano() == 0;
        d = Duration.ofSeconds(1).minus(1, ChronoUnit.NANOS);
        //@ check d.getSeconds() == 0 && d.getNano() == 999999999;
    }

    //@ requires 0 <= n <= 1000000;
    public static void symbolic(long n) {
        Duration d = Duration.of(n, ChronoUnit.SECONDS);
        //@ check d.getSeconds() == n && d.getNano() == 0;
        d = d.plus(n, ChronoUnit.SECONDS);
        //@ check d.getSeconds() == 2 * n;
    }

    public static void truncated() {
        Duration d = Duration.ofSeconds(3725, 5).truncatedTo(ChronoUnit.HOURS);
        //@ check d.getSeconds() == 3600 && d.getNano() == 0;
        d = Duration.ofSeconds(3725, 5).truncatedTo(ChronoUnit.SECONDS);
        //@ check d.getSeconds() == 3725 && d.getNano() == 0;
    }

    public static void units() {
        Duration d = Duration.ofSeconds(1);
        //@ check d.getUnits().size() == 2;
        //@ check d.getUnits().get(0) == ChronoUnit.SECONDS;
    }

    public static void text() {
        String s = Duration.ofSeconds(5).toString();
        //@ check s.length() >= 4;
        try {
            Duration d = Duration.parse("PT5S");
        } catch (java.time.format.DateTimeParseException e) {
        }
    }

    public static void estimated() {
        try {
            Duration d = Duration.of(1, ChronoUnit.MONTHS);
        } catch (java.time.DateTimeException e) {
            System.out.println("estimated unit");
        }
    }

    public static void overflow() {
        try {
            Duration d = Duration.of(Long.MAX_VALUE, ChronoUnit.HOURS);
            //@ unreachable;
        } catch (ArithmeticException e) {
            System.out.println("overflow");
        }
    }

    public static void wrong_of() {
        Duration d = Duration.of(3, ChronoUnit.HOURS);
        //@ check d.getSeconds() == 180;
    }

    public static void wrong_minus() {
        Duration d = Duration.ofSeconds(10).minus(1, ChronoUnit.MINUTES);
        //@ check d.getSeconds() == 9;
    }

    public static void wrong_truncated() {
        Duration d = Duration.ofSeconds(3725).truncatedTo(ChronoUnit.HOURS);
        //@ check d.getSeconds() == 3725;
    }
}
