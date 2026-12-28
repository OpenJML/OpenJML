import java.util.concurrent.TimeUnit;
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
        wrong_overflow_1();
        wrong_overflow_2();
        wrong_overflow_3();
        wrong_overflow_4();
        wrong_overflow_5();
        wrong_overflow_6();
        wrong_overflow_7();
        wrong_overflow_8();
        wrong_overflow_9();
        wrong_overflow_10();
        wrong_overflow_11();
        wrong_overflow_12();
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
    public static void wrong_overflow_1() {
        TimeUnit.DAYS.toNanos(Long.MAX_VALUE);
    }

    public static void wrong_overflow_2() {
        TimeUnit.DAYS.toNanos(Long.MIN_VALUE);
    }

    public static void wrong_overflow_3() {
        TimeUnit.DAYS.toMicros(Long.MAX_VALUE);
    }

    public static void wrong_overflow_4() {
        TimeUnit.DAYS.toMicros(Long.MIN_VALUE);
    }

    public static void wrong_overflow_5() {
        TimeUnit.DAYS.toMillis(Long.MAX_VALUE);
    }

    public static void wrong_overflow_6() {
        TimeUnit.DAYS.toMillis(Long.MIN_VALUE);
    }

    public static void wrong_overflow_7() {
        TimeUnit.DAYS.toSeconds(Long.MAX_VALUE);
    }

    public static void wrong_overflow_8() {
        TimeUnit.DAYS.toSeconds(Long.MIN_VALUE);
    }

    public static void wrong_overflow_9() {
        TimeUnit.DAYS.toMinutes(Long.MAX_VALUE);
    }

    public static void wrong_overflow_10() {
        TimeUnit.DAYS.toMinutes(Long.MIN_VALUE);
    }

    public static void wrong_overflow_11() {
        TimeUnit.DAYS.toHours(Long.MAX_VALUE);
    }

    public static void wrong_overflow_12() {
        TimeUnit.DAYS.toHours(Long.MIN_VALUE);
    }
}
