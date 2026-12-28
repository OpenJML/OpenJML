import java.util.*;

// Statements that are not provable: each method has exactly one error, on the line marked ERROR.
// In two folders because of the time limit for a test
public class TestGregorianCalendarFail2 {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        TimeZone.setDefault(TimeZone.getTimeZone("GMT")); // for reproducible results
        TimeZone other = TimeZone.getTimeZone("GMT+5");
        wrong_setLenientValue();
        wrong_setBadEra();
        wrong_nonLenient();
        wrong_add();
        wrong_addMonth();
        wrong_gregorianChange();
        wrong_before();
        wrong_cloned();
        wrong_zone(other);
        wrong_displayNameNull();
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

    public static void wrong_setLenientValue() {
        GregorianCalendar g = at(1000000000000L);
        g.set(Calendar.MONTH, 100);
        int n = g.get(Calendar.MONTH);
        //@ check n == 100; // ERROR
    }

    public static void wrong_setBadEra() {
        GregorianCalendar g = at(1000000000000L);
        g.set(Calendar.ERA, 5); // rejected even by a lenient calendar
        try {
            long t = g.getTimeInMillis();
        } catch (IllegalArgumentException e) {
            //@ check false; // ERROR
        }
    }

    public static void wrong_nonLenient() {
        GregorianCalendar g = at(1000000000000L);
        g.setLenient(false);
        g.set(Calendar.MONTH, 100);
        try {
            int n = g.get(Calendar.MONTH);
        } catch (IllegalArgumentException e) {
            //@ check false; // ERROR
        }
    }

    public static void wrong_add() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.HOUR_OF_DAY, 2);
        //@ check g.getTimeInMillis() == 1000000000002L; // ERROR
    }

    public static void wrong_addMonth() {
        GregorianCalendar g = at(1000000000000L);
        int n = g.get(Calendar.MONTH);
        g.add(Calendar.MONTH, 5);
        int k = g.get(Calendar.MONTH);
        //@ check k == n + 5; // ERROR
    }

    public static void wrong_gregorianChange() {
        GregorianCalendar g = new GregorianCalendar();
        g.setGregorianChange(new Date(Long.MIN_VALUE));
        //@ check g.isLeapYear(1500); // ERROR
    }

    public static void wrong_before() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = at(2000L);
        //@ check h.before(g); // ERROR
    }

    public static void wrong_cloned() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = (GregorianCalendar)g.clone();
        h.setTimeInMillis(5);
        //@ check g.getTimeInMillis() == 5; // ERROR
    }

    public static void wrong_zone(TimeZone zone) {
        GregorianCalendar g = at(1000000000000L);
        int h = g.get(Calendar.HOUR);
        g.setTimeZone(zone);
        int k = g.get(Calendar.HOUR);
        //@ check h == k; // ERROR
    }

    public static void wrong_displayNameNull() {
        GregorianCalendar g = at(1000000000000L);
        /*@ nullable */ String x = g.getDisplayName(Calendar.MONTH, Calendar.LONG, Locale.US);
        //@ check x == null; // ERROR
    }
}
