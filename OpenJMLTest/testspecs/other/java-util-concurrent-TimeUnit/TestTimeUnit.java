import java.util.concurrent.TimeUnit;
import java.time.temporal.ChronoUnit;
public class TestTimeUnit {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        toSmaller();
        toLarger();
        convert();
        limits();
        wrong_toSmaller();
        wrong_toLarger();
        wrong_convert_1();
        wrong_convert_2();
        overflow_1();
        overflow_2();
        overflow_3();
        overflow_4();
        overflow_5();
        overflow_6();
        overflow_7();
        overflow_8();
        overflow_9();
        overflow_10();
        overflow_11();
        overflow_12();
        saturate();
        chronoUnit();
        convert_null();
        waits(new Object(), new Thread());
        System.out.println("DONE");
    }

    // From a larger unit to a smaller one, or the same
    public static void toSmaller() {
        long r;
        r = TimeUnit.DAYS.toNanos(-2);
        //@ check r == -172800000000000L;
        r = TimeUnit.DAYS.toMicros(-2);
        //@ check r == -172800000000L;
        r = TimeUnit.DAYS.toMillis(-2);
        //@ check r == -172800000L;
        r = TimeUnit.DAYS.toSeconds(-2);
        //@ check r == -172800L;
        r = TimeUnit.DAYS.toMinutes(-2);
        //@ check r == -2880L;
        r = TimeUnit.DAYS.toHours(-2);
        //@ check r == -48L;
        r = TimeUnit.DAYS.toDays(-2);
        //@ check r == -2L;
    }

    // From a smaller unit to a larger one: rounds toward zero
    public static void toLarger() {
        long r;
        r = TimeUnit.NANOSECONDS.toMicros(2999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toMicros(-2999L);
        //@ check r == -2;
        r = TimeUnit.NANOSECONDS.toMillis(2999999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toMillis(-2999999L);
        //@ check r == -2;
        r = TimeUnit.NANOSECONDS.toSeconds(2999999999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toSeconds(-2999999999L);
        //@ check r == -2;
        r = TimeUnit.NANOSECONDS.toMinutes(179999999999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toMinutes(-179999999999L);
        //@ check r == -2;
        r = TimeUnit.NANOSECONDS.toHours(10799999999999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toHours(-10799999999999L);
        //@ check r == -2;
        r = TimeUnit.NANOSECONDS.toDays(259199999999999L);
        //@ check r == 2;
        r = TimeUnit.NANOSECONDS.toDays(-259199999999999L);
        //@ check r == -2;
    }

    // convert saturates
    public static void convert() {
        long r = TimeUnit.SECONDS.convert(2, TimeUnit.HOURS);
        //@ check r == 7200;
        r = TimeUnit.HOURS.convert(7199, TimeUnit.SECONDS);
        //@ check r == 1;
        r = TimeUnit.NANOSECONDS.convert(Long.MAX_VALUE, TimeUnit.DAYS);
        //@ check r == Long.MAX_VALUE;
        r = TimeUnit.NANOSECONDS.convert(Long.MIN_VALUE, TimeUnit.DAYS);
        //@ check r == Long.MIN_VALUE;
    }

    // The largest and smallest arguments whose result is in range
    public static void limits() {
        long r = TimeUnit.MICROSECONDS.toNanos(9223372036854775L);
        //@ check r == 9223372036854775000L;
        r = TimeUnit.MICROSECONDS.toNanos(-9223372036854775L);
        //@ check r == -9223372036854775000L;
    }

    public static void wrong_toSmaller() {
        long r = TimeUnit.DAYS.toHours(-2);
        //@ check r != -48;
    }

    public static void wrong_toLarger() {
        long r = TimeUnit.SECONDS.toHours(7199);
        //@ check r != 1;
    }

    public static void wrong_convert_1() {
        long r = TimeUnit.SECONDS.convert(2, TimeUnit.HOURS);
        //@ check r != 7200;
    }

    public static void wrong_convert_2() {
        long r = TimeUnit.NANOSECONDS.convert(Long.MIN_VALUE, TimeUnit.DAYS);
        //@ check r != Long.MIN_VALUE;
    }

    // These conversions are out of range, which their preconditions exclude (#1359)
    public static void overflow_1() {
        long r = TimeUnit.DAYS.toNanos(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_2() {
        long r = TimeUnit.DAYS.toNanos(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void overflow_3() {
        long r = TimeUnit.DAYS.toMicros(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_4() {
        long r = TimeUnit.DAYS.toMicros(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void overflow_5() {
        long r = TimeUnit.DAYS.toMillis(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_6() {
        long r = TimeUnit.DAYS.toMillis(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void overflow_7() {
        long r = TimeUnit.DAYS.toSeconds(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_8() {
        long r = TimeUnit.DAYS.toSeconds(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void overflow_9() {
        long r = TimeUnit.DAYS.toMinutes(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_10() {
        long r = TimeUnit.DAYS.toMinutes(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void overflow_11() {
        long r = TimeUnit.DAYS.toHours(Long.MAX_VALUE);
        //@ check r == Long.MAX_VALUE;
    }

    public static void overflow_12() {
        long r = TimeUnit.DAYS.toHours(Long.MIN_VALUE);
        //@ check r == Long.MIN_VALUE;
    }

    public static void saturate() {
        long a = TimeUnit.DAYS.toNanos(Long.MAX_VALUE);
        long b = TimeUnit.DAYS.toNanos(Long.MIN_VALUE);
        long c = TimeUnit.HOURS.toMillis(Long.MAX_VALUE);
        //@ check a == Long.MAX_VALUE && b == Long.MIN_VALUE && c == Long.MAX_VALUE;
    }

    public static void chronoUnit() {
        //@ check TimeUnit.SECONDS.toChronoUnit() == ChronoUnit.SECONDS && TimeUnit.DAYS.toChronoUnit() == ChronoUnit.DAYS;
        //@ check TimeUnit.of(ChronoUnit.HOURS).toChronoUnit() == ChronoUnit.HOURS;
        boolean t1 = false, t2 = false;
        try { TimeUnit.of(ChronoUnit.WEEKS); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { TimeUnit.of(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void convert_null() {
        boolean thrown = false;
        try { TimeUnit.SECONDS.convert(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }

    public static void waits(Object o, Thread t) {
        int k = 0;
        try {
            TimeUnit.SECONDS.timedWait(o, 0L);
            TimeUnit.SECONDS.timedJoin(t, -1L);
            TimeUnit.SECONDS.sleep(0L);
            k = 1;
        } catch (InterruptedException e) {
        }
        //@ check k == 1;
        try { TimeUnit.NANOSECONDS.sleep(1L); k = 2; } catch (InterruptedException e) { k = 2; }
        //@ check k == 2;
    }
}
