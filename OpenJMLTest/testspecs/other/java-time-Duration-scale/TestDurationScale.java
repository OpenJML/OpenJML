import java.time.Duration;

// Tests of multipliedBy and dividedBy
public class TestDurationScale {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        multiply();
        divide();
        ratio();
        symbolic(3L);
        zeroDivisor(Duration.ofSeconds(1));
        overflow();
        wrong_multiply();
        wrong_divide();
        wrong_ratio();
        try {
            wrong_divideByZero();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        System.out.println("DONE");
    }

    public static void multiply() {
        Duration d = Duration.ofSeconds(2, 500000000).multipliedBy(3);
        //@ check d.getSeconds() == 7 && d.getNano() == 500000000;
        d = Duration.ofSeconds(2, 500000000).multipliedBy(-1);
        //@ check d.getSeconds() == -3 && d.getNano() == 500000000;
        d = Duration.ofSeconds(5).multipliedBy(0);
        //@ check d.isZero();
    }

    public static void divide() {
        Duration d = Duration.ofSeconds(5).dividedBy(2);
        //@ check d.getSeconds() == 2 && d.getNano() == 500000000;
        d = Duration.ofSeconds(1).dividedBy(3);
        //@ check d.getSeconds() == 0 && d.getNano() == 333333333;
        d = Duration.ofNanos(-5).dividedBy(2); // rounded toward zero
        //@ check d.getSeconds() == -1 && d.getNano() == 999999998;
    }

    public static void ratio() {
        long n = Duration.ofMinutes(5).dividedBy(Duration.ofSeconds(7));
        //@ check n == 42;
        n = Duration.ofSeconds(-5).dividedBy(Duration.ofSeconds(2));
        //@ check n == -2;
    }

    //@ requires 0 <= s <= 1000000;
    public static void symbolic(long s) {
        Duration d = Duration.ofSeconds(s).multipliedBy(60);
        //@ check d.getSeconds() == 60 * s && d.getNano() == 0;
        d = d.dividedBy(60);
        //@ check d.getSeconds() == s;
    }

    public static void zeroDivisor(Duration d) {
        try {
            d.dividedBy(0);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            d.dividedBy(Duration.ZERO);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void overflow() {
        try {
            Duration.ofSeconds(Long.MAX_VALUE).multipliedBy(2);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
        try {
            Duration.ofSeconds(Long.MIN_VALUE).dividedBy(-1);
            //@ unreachable;
        } catch (ArithmeticException e) {
        }
    }

    public static void wrong_multiply() {
        Duration d = Duration.ofSeconds(2, 500000000).multipliedBy(3);
        //@ check d.getSeconds() == 6;
    }

    public static void wrong_divide() {
        Duration d = Duration.ofNanos(-5).dividedBy(2);
        //@ check d.getNano() == 999999997;
    }

    public static void wrong_ratio() {
        long n = Duration.ofSeconds(-5).dividedBy(Duration.ofSeconds(2));
        //@ check n == -3;
    }

    public static void wrong_divideByZero() {
        Duration.ofSeconds(1).dividedBy(0);
    }
}
