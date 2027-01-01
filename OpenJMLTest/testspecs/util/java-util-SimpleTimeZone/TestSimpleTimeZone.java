import java.util.*;

public class TestSimpleTimeZone {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        noDaylight(5, "X");
        daylight();
        savings(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000), 1800000);
        badSavings(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000), 0);
        nullID(null);
        badConstructor();
        zeroSavings();
        setStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        clearStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badMonthStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badDayStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badTimeStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badWeekStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badInMonthStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badAfterStart(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        setEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        clearEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badMonthEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badDayEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badTimeEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badWeekEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badInMonthEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badAfterEnd(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        turnOn();
        badEra(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badDayOfWeek(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        badMillis(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        offset(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        setRaw(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        copy(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000));
        compare(new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000), null);
        System.out.println("DONE");
    }

    public static void noDaylight(int r, String i) {
        SimpleTimeZone z = new SimpleTimeZone(r, i);
        int n = z.getRawOffset();
        /*@ nullable */ String j = z.getID();
        boolean b = z.useDaylightTime();
        int s = z.getDSTSavings();
        int o = z.getOffset(0L);
        //@ check n == r && j == i && !b && s == 0 && o == r;
    }

    public static void daylight() {
        SimpleTimeZone z = new SimpleTimeZone(3600000, "X", 2, -1, 1, 7200000, 9, -1, 1, 7200000);
        boolean b = z.useDaylightTime();
        int s = z.getDSTSavings();
        int r = z.getRawOffset();
        //@ check b && s == 3600000 && r == 3600000;
    }

    public static void savings(SimpleTimeZone z, int s) {
        //@ assume s > 0;
        z.setDSTSavings(s);
        boolean b = z.useDaylightTime();
        int n = z.getDSTSavings();
        //@ check n == (b ? s : 0);
    }

    public static void badSavings(SimpleTimeZone z, int s) {
        //@ assume s <= 0;
        try {
            z.setDSTSavings(s);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullID(/*@ nullable */ String i) {
        //@ assume i == null;
        try {
            new SimpleTimeZone(0, i);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badConstructor() {
        try {
            new SimpleTimeZone(0, "X", 12, 1, 0, 0, 9, -1, 1, 7200000);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void zeroSavings() {
        try {
            new SimpleTimeZone(0, "X", 2, 1, 0, 0, 9, -1, 1, 7200000, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void setStart(SimpleTimeZone z) {
        int r = z.getRawOffset();
        z.setStartRule(3, 15, 0);
        z.setStartRule(3, 2, 1, 0);
        z.setStartRule(1, 28, 1, 0, true);
        int q = z.getRawOffset();
        //@ check q == r;
    }

    public static void clearStart(SimpleTimeZone z) {
        z.setStartRule(0, 0, 0);
        boolean b = z.useDaylightTime();
        int n = z.getDSTSavings();
        //@ check !b && n == 0;
    }

    public static void badMonthStart(SimpleTimeZone z) {
        try {
            z.setStartRule(12, 1, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDayStart(SimpleTimeZone z) {
        try {
            z.setStartRule(1, 29, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badTimeStart(SimpleTimeZone z) {
        try {
            z.setStartRule(1, 1, 86400001);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badWeekStart(SimpleTimeZone z) {
        try {
            z.setStartRule(1, 1, 8, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInMonthStart(SimpleTimeZone z) {
        try {
            z.setStartRule(1, 6, 1, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badAfterStart(SimpleTimeZone z) {
        try {
            z.setStartRule(3, 31, 1, 0, true);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void setEnd(SimpleTimeZone z) {
        int r = z.getRawOffset();
        z.setEndRule(3, 15, 0);
        z.setEndRule(3, 2, 1, 0);
        z.setEndRule(1, 28, 1, 0, true);
        int q = z.getRawOffset();
        //@ check q == r;
    }

    public static void clearEnd(SimpleTimeZone z) {
        z.setEndRule(0, 0, 0);
        boolean b = z.useDaylightTime();
        int n = z.getDSTSavings();
        //@ check !b && n == 0;
    }

    public static void badMonthEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(12, 1, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDayEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(1, 29, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badTimeEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(1, 1, 86400001);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badWeekEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(1, 1, 8, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInMonthEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(1, 6, 1, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badAfterEnd(SimpleTimeZone z) {
        try {
            z.setEndRule(3, 31, 1, 0, true);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void turnOn() {
        SimpleTimeZone z = new SimpleTimeZone(0, "X");
        z.setStartRule(3, 1, 0);
        boolean a = z.useDaylightTime();
        z.setEndRule(9, 1, 0);
        boolean b = z.useDaylightTime();
        //-RAC@ check !a && b;
    }

    public static void badEra(SimpleTimeZone z) {
        try {
            z.getOffset(2, 2020, 1, 1, 1, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDayOfWeek(SimpleTimeZone z) {
        try {
            z.getOffset(1, 2020, 1, 1, 0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badMillis(SimpleTimeZone z) {
        try {
            z.getOffset(1, 2020, 1, 1, 1, 86400000);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void offset(SimpleTimeZone z) {
        boolean b = z.useDaylightTime();
        try {
            int n = z.getOffset(GregorianCalendar.AD, 2020, 6, 1, 1, 0);
            int r = z.getRawOffset();
            //@ check !b ==> n == r;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void setRaw(SimpleTimeZone z) {
        boolean b = z.useDaylightTime();
        z.setRawOffset(17);
        z.setStartYear(2000);
        boolean c = z.useDaylightTime();
        int r = z.getRawOffset();
        //@ check b == c && r == 17;
    }

    public static void copy(SimpleTimeZone z) {
        SimpleTimeZone c = (SimpleTimeZone)z.clone();
        int r = z.getRawOffset();
        int q = c.getRawOffset();
        boolean a = z.useDaylightTime();
        boolean b = c.useDaylightTime();
        //@ check r == q && a == b;
    }

    public static void compare(SimpleTimeZone z, /*@ nullable */ Object o) {
        boolean b = z.equals(o);
        boolean c = z.equals(z);
        boolean d = z.hasSameRules(z);
        boolean e = z.hasSameRules(null);
        //@ check (o == null ==> !b) && c && d && !e;
    }
}
