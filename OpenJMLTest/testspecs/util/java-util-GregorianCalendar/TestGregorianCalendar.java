import java.util.*;

// Provable statements; those that are not provable are in java-util-GregorianCalendar-escfail*
public class TestGregorianCalendar {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        TimeZone.setDefault(TimeZone.getTimeZone("GMT")); // for reproducible results
        TimeZone other = TimeZone.getTimeZone("GMT+5");
        construct();
        constructZone(other);
        constructDate();
        time();
        getTimeFresh();
        getRanges();
        getStable();
        getBadField();
        set();
        setDate();
        setBadField();
        clear();
        addHour();
        addMinute();
        addSecond();
        addMillisecond();
        addZero();
        addMonth();
        addDay();
        addBadField();
        rollZero();
        roll();
        rollUp();
        rollBadField();
        leapYear();
        gregorianChange();
        limits();
        limitBadField();
        order();
        compareToNull();
        equalitySelf(at(1000L));
        equalityNull(at(1000L));
        equalityType(at(1000L));
        equality();
        cloned();
        clonedEqual(at(1000L));
        clonedHash();
        modes();
        zone(other);
        weekDate();
        conversions();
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

    public static void construct() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g.isLenient();
        boolean s = g.isSet(Calendar.WEEK_OF_YEAR);
        //@ check s;
    }

    public static void constructZone(TimeZone zone) {
        GregorianCalendar g = new GregorianCalendar(zone);
        GregorianCalendar h = new GregorianCalendar(zone, Locale.US);
        GregorianCalendar k = new GregorianCalendar(Locale.US);
        //@ check g != h && g.isLenient() && h.isLenient() && k.isLenient();
        //-RAC@ check g.zone == zone && h.zone == zone;
    }

    public static void constructDate() {
        GregorianCalendar g = new GregorianCalendar(2024, Calendar.FEBRUARY, 30);
        GregorianCalendar h = new GregorianCalendar(2024, 14, 1, 10, 30);
        GregorianCalendar k = new GregorianCalendar(2024, 1, 1, 10, 30, 99);
        int d = g.get(Calendar.DAY_OF_MONTH);
        //@ check 1 <= d <= 31;
        int n = h.get(Calendar.MONTH);
        //@ check 0 <= n <= 11;
        int s = k.get(Calendar.SECOND);
        //@ check 0 <= s <= 59;
        boolean b = k.isSet(Calendar.SECOND);
        //@ check b;
    }

    public static void time() {
        GregorianCalendar g = new GregorianCalendar();
        g.setTimeInMillis(1000);
        //@ check g.getTimeInMillis() == 1000;
        Date d = g.getTime();
        //@ check d.getTime() == 1000;
        g.setTime(new Date(-5L));
        //@ check g.getTimeInMillis() == -5;
        //@ check d.getTime() == 1000;
    }

    public static void getTimeFresh() {
        GregorianCalendar g = at(1000000000000L);
        Date d = g.getTime();
        Date e = g.getTime();
        //@ check d != e;
    }

    public static void getRanges() {
        GregorianCalendar g = at(1000000000000L);
        //@ check 0 <= g.get(Calendar.ERA) <= 1;
        //@ check g.get(Calendar.YEAR) >= 1;
        //@ check 0 <= g.get(Calendar.MONTH) <= 11;
        //@ check 1 <= g.get(Calendar.DAY_OF_WEEK) <= 7;
        //@ check 0 <= g.get(Calendar.MINUTE) <= 59;
        //@ check 0 <= g.get(Calendar.MILLISECOND) <= 999;
        //@ check g.get(Calendar.HOUR_OF_DAY) == 12*g.get(Calendar.AM_PM) + g.get(Calendar.HOUR);
    }

    public static void getStable() {
        GregorianCalendar g = at(1000000000000L);
        int a = g.get(Calendar.DAY_OF_YEAR);
        boolean s = g.isSet(Calendar.YEAR);
        int b = g.get(Calendar.DAY_OF_YEAR);
        //@ check a == b;
    }

    public static void getBadField() {
        GregorianCalendar g = at(1000000000000L);
        try {
            g.get(Calendar.FIELD_COUNT);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {
            //@ check g.getTimeInMillis() == 1000000000000L;
        }
    }

    public static void set() {
        GregorianCalendar g = at(1000000000000L);
        g.set(Calendar.MONTH, 100);
        int n = g.get(Calendar.MONTH);
        //@ check 0 <= n <= 11;
        boolean s = g.isSet(Calendar.MONTH);
        //@ check s;
    }

    public static void setDate() {
        GregorianCalendar g = at(1000000000000L);
        g.set(2024, 1, 29);
        g.set(2024, 1, 29, 12, 0);
        g.set(2024, 1, 29, 12, 0, 0);
        boolean s = g.isSet(Calendar.SECOND);
        //@ check s;
        long t = g.getTimeInMillis();
        //@ check t == g.getTimeInMillis();
    }

    public static void setBadField() {
        GregorianCalendar g = at(1000000000000L);
        try {
            g.set(Calendar.FIELD_COUNT, 0);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {}
    }

    public static void clear() {
        GregorianCalendar g = at(1000000000000L);
        g.clear();
        g.set(Calendar.YEAR, 2000);
        g.set(Calendar.MONTH, 3);
        boolean t = g.isSet(Calendar.MONTH);
        //@ check t;
        g.clear(Calendar.YEAR);
        long x = g.getTimeInMillis();
    }

    public static void addHour() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.HOUR, 2);
        //@ check g.getTimeInMillis() == 1000007200000L;
    }

    public static void addMinute() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.MINUTE, -3);
        //@ check g.getTimeInMillis() == 999999820000L;
    }

    public static void addSecond() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.SECOND, 4);
        //@ check g.getTimeInMillis() == 1000000004000L;
    }

    public static void addMillisecond() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.MILLISECOND, 5);
        //@ check g.getTimeInMillis() == 1000000000005L;
    }

    public static void addZero() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.MONTH, 0);
        //@ check g.getTimeInMillis() == 1000000000000L;
    }

    public static void addMonth() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.MONTH, 5);
        int n = g.get(Calendar.MONTH);
        //@ check 0 <= n <= 11;
    }

    public static void addDay() {
        GregorianCalendar g = at(1000000000000L);
        g.add(Calendar.DAY_OF_MONTH, 5);
        //@ check g.isLenient();
        long t = g.getTimeInMillis();
    }

    public static void addBadField() {
        GregorianCalendar g = at(1000000000000L);
        try {
            g.add(Calendar.ZONE_OFFSET, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            //@ check g.getTimeInMillis() == 1000000000000L;
        }
        g.add(Calendar.ZONE_OFFSET, 0);
    }

    public static void rollZero() {
        GregorianCalendar g = at(1000000000000L);
        g.roll(Calendar.MINUTE, 0);
        //@ check g.getTimeInMillis() == 1000000000000L;
    }

    public static void roll() {
        GregorianCalendar g = at(1000000000000L);
        g.roll(Calendar.MINUTE, 70);
        int n = g.get(Calendar.MINUTE);
        //@ check 0 <= n <= 59;
    }

    public static void rollUp() {
        GregorianCalendar g = at(1000000000000L);
        g.roll(Calendar.MONTH, true);
        int n = g.get(Calendar.MONTH);
        //@ check 0 <= n <= 11;
    }

    public static void rollBadField() {
        GregorianCalendar g = at(1000000000000L);
        try {
            g.roll(Calendar.DST_OFFSET, false);
            //@ unreachable;
        } catch (IllegalArgumentException e) {}
    }

    public static void leapYear() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g.isLeapYear(2024);
        //@ check g.isLeapYear(2000);
        //@ check !g.isLeapYear(1900);
        //@ check !g.isLeapYear(2023);
        //@ check g.isLeapYear(1500); // Julian
    }

    public static void gregorianChange() {
        GregorianCalendar g = at(1000000000000L);
        Date d = g.getGregorianChange();
        //@ check d.getTime() == -12219292800000L;
        g.setGregorianChange(new Date(0L));
        Date e = g.getGregorianChange();
        //@ check e.getTime() == 0 && d != e;
        //@ check g.getTimeInMillis() == 1000000000000L;
    }

    public static void limits() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g.getMinimum(Calendar.MONTH) == 0 && g.getMaximum(Calendar.MONTH) == 11;
        //@ check g.getMinimum(Calendar.DAY_OF_MONTH) == 1 && g.getMaximum(Calendar.DAY_OF_MONTH) == 31;
        //@ check g.getMaximum(Calendar.WEEK_OF_YEAR) == 53;
        //@ check g.getGreatestMinimum(Calendar.HOUR) == 0;
        //@ check g.getLeastMaximum(Calendar.DAY_OF_MONTH) <= 28;
        //@ check g.getLeastMaximum(Calendar.HOUR_OF_DAY) == 23;
        //@ check g.getActualMinimum(Calendar.MONTH) == 0;
        //@ check g.getActualMaximum(Calendar.MINUTE) == 59;
        //@ check 1 <= g.getActualMaximum(Calendar.DAY_OF_MONTH) <= 31;
    }

    public static void limitBadField() {
        GregorianCalendar g = new GregorianCalendar();
        try {
            int n = g.getMinimum(Calendar.FIELD_COUNT);
            //@ unreachable;
        } catch (ArrayIndexOutOfBoundsException e) {}
    }

    public static void order() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = at(2000L);
        //@ check g.before(h) && h.after(g) && !g.after(h) && !g.before(g);
        //@ check !g.before(null) && !g.after("x");
        int c = g.compareTo(h);
        //@ check c < 0;
        c = h.compareTo(g);
        //@ check c > 0;
    }

    public static void compareToNull() {
        GregorianCalendar g = new GregorianCalendar();
        try {
            int c = g.compareTo(null);
            //@ unreachable;
        } catch (NullPointerException e) {}
    }

    public static void equalitySelf(GregorianCalendar g) {
        boolean b = g.equals(g);
        //@ check b;
    }

    public static void equalityNull(GregorianCalendar g) {
        boolean b = g.equals(null);
        //@ check !b;
    }

    public static void equalityType(GregorianCalendar g) {
        boolean b = g.equals("x");
        //@ check !b;
    }

    public static void equality() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = at(2000L);
        boolean b = g.equals(h);
        //@ check !b;
    }

    public static void cloned() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = (GregorianCalendar)g.clone();
        //@ check g != h;
        //@ check h.getTimeInMillis() == 1000;
        h.setTimeInMillis(5);
        //@ check g.getTimeInMillis() == 1000;
    }

    public static void clonedEqual(GregorianCalendar g) {
        GregorianCalendar h = (GregorianCalendar)g.clone();
        //-RAC@ check g.isEqualTo(h);
        //+RAC@ check g.equals(h);
    }

    public static void clonedHash() {
        GregorianCalendar g = at(1000L);
        GregorianCalendar h = (GregorianCalendar)g.clone();
        int i = g.hashCode();
        int j = h.hashCode();
        //+RAC@ check i == j; // ESC does not prove this, since equality of TimeZones is not specified
    }

    public static void modes() {
        GregorianCalendar g = at(1000000000000L);
        g.setLenient(false);
        //@ check !g.isLenient();
        g.setFirstDayOfWeek(Calendar.TUESDAY);
        g.setMinimalDaysInFirstWeek(3);
        //@ check g.getFirstDayOfWeek() == Calendar.TUESDAY && g.getMinimalDaysInFirstWeek() == 3;
        //@ check !g.isLenient();
        //@ check g.getTimeInMillis() == 1000000000000L;
    }

    public static void zone(TimeZone zone) {
        GregorianCalendar g = at(1000000000000L);
        g.setTimeZone(zone);
        //@ check g.getTimeInMillis() == 1000000000000L;
        TimeZone z = g.getTimeZone();
    }

    public static void weekDate() {
        GregorianCalendar g = at(1000000000000L);
        //@ check g.isWeekDateSupported();
        g.setWeekDate(2024, 5, Calendar.MONDAY);
        int y = g.getWeekYear();
        int n = g.getWeeksInWeekYear();
        long t = g.getTimeInMillis();
        try {
            g.setWeekDate(2024, 5, 8);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
            //@ check g.getTimeInMillis() == t;
        }
    }

    public static void conversions() {
        GregorianCalendar g = at(1000000000000L);
        String t = g.getCalendarType();
        boolean b = t.equals("gregory");
        //@ check b;
        String s = g.toString();
        /*@ nullable */ String x = g.getDisplayName(Calendar.YEAR, Calendar.LONG, Locale.US);
        //@ check x == null;
        java.time.Instant i = g.toInstant();
        java.time.ZonedDateTime z = g.toZonedDateTime();
        GregorianCalendar h = GregorianCalendar.from(z);
        //@ check h != g && h.getFirstDayOfWeek() == Calendar.MONDAY && h.getMinimalDaysInFirstWeek() == 4;
    }
}
