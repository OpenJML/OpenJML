import java.util.*;

// Statements that are not provable: each method has exactly one error, on the line marked ERROR.
// In two folders because of the time limit for a test
public class TestGregorianCalendarFail {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        TimeZone.setDefault(TimeZone.getTimeZone("GMT")); // for reproducible results
        TimeZone other = TimeZone.getTimeZone("GMT+5");
        wrong_constructLenient();
        wrong_constructZoneNull();
        wrong_constructDateLenient();
        wrong_time();
        wrong_getTimeFresh();
        wrong_setTimeNull();
        wrong_getRange();
        wrong_getAfterChange();
        wrong_getBadField();
        wrong_leapYearGregorian();
        wrong_leapYearJulian();
        wrong_getMaximum();
        wrong_getActualMaximum();
        System.out.println("DONE");
    }

    //@ public normal_behavior
    //@   ensures \fresh(\result);
    //-RAC@   ensures !\result._pending && \result._computable && \result.gregorianCutover == GregorianCalendar.DEFAULT_GREGORIAN_CUTOVER;
    //@   ensures \result.isLenient() && \result.getTimeInMillis() == millis;
    //@ pure
    public static GregorianCalendar at(long millis) {
        GregorianCalendar g = new GregorianCalendar();
        g.setTimeInMillis(millis);
        return g;
    }

    public static void wrong_constructLenient() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check !g.isLenient(); // ERROR
    }

    public static void wrong_constructZoneNull() {
        try {
            GregorianCalendar g = new GregorianCalendar((TimeZone)null); // ERROR
        } catch (NullPointerException e) {}
    }

    public static void wrong_constructDateLenient() {
        // 30 February becomes 1 March
        GregorianCalendar g = new GregorianCalendar(2024, Calendar.FEBRUARY, 30);
        int d = g.get(Calendar.DAY_OF_MONTH);
        //@ check d == 30; // ERROR
    }

    public static void wrong_time() {
        GregorianCalendar g = at(1000000000000L);
        g.setTimeInMillis(1000);
        //@ check g.getTimeInMillis() == 1000000000000L; // ERROR
    }

    public static void wrong_getTimeFresh() {
        GregorianCalendar g = at(1000000000000L);
        Date d = g.getTime();
        Date e = g.getTime();
        //@ check d == e; // ERROR
    }

    public static void wrong_setTimeNull() {
        GregorianCalendar g = new GregorianCalendar();
        try {
            g.setTime(null); // ERROR
        } catch (NullPointerException e) {}
    }

    public static void wrong_getRange() {
        GregorianCalendar g = at(1000000000000L);
        //@ check g.get(Calendar.MONTH) >= 12; // ERROR
    }

    public static void wrong_getAfterChange() {
        GregorianCalendar g = at(1000000000000L);
        int a = g.get(Calendar.MILLISECOND);
        g.setTimeInMillis(1000000000001L);
        int b = g.get(Calendar.MILLISECOND);
        //@ check a == b; // ERROR
    }

    public static void wrong_getBadField() {
        GregorianCalendar g = at(1000000000000L);
        try {
            g.get(-1);
        } catch (ArrayIndexOutOfBoundsException e) {
            //@ check false; // ERROR
        }
    }

    public static void wrong_leapYearGregorian() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g.isLeapYear(1900); // ERROR
    }

    public static void wrong_leapYearJulian() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check !g.isLeapYear(1500); // ERROR
    }

    public static void wrong_getMaximum() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g.getMaximum(Calendar.MONTH) == 12; // ERROR
    }

    public static void wrong_getActualMaximum() {
        GregorianCalendar g = new GregorianCalendar(2023, Calendar.FEBRUARY, 1);
        //@ check g.getActualMaximum(Calendar.DAY_OF_MONTH) == 31; // ERROR
    }
}
