import java.util.*;

public class TestTimeZone {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get("GMT+2");
        getNull(null);
        setRawOffset(TimeZone.getTimeZone("GMT+2"));
        setID(TimeZone.getTimeZone("GMT+2"));
        setNullID(TimeZone.getTimeZone("GMT+2"));
        useDefault(TimeZone.getTimeZone("GMT+2"));
        names(TimeZone.getTimeZone("GMT+2"));
        badStyle(TimeZone.getTimeZone("GMT+2"), 2);
        localeNull(TimeZone.getTimeZone("GMT+2"));
        dateNull(TimeZone.getTimeZone("GMT+2"));
        copy(TimeZone.getTimeZone("GMT+2"));
        rules(TimeZone.getTimeZone("GMT+2"), TimeZone.getTimeZone("UTC"));
        savings(TimeZone.getTimeZone("GMT+2"));
        ids();
        System.out.println("DONE");
    }

    public static void get(String x) {
        TimeZone z = TimeZone.getTimeZone(x);
        /*@ nullable */ String i = z.getID();
        //@ check i != null;
    }

    public static void getNull(/*@ nullable */ String x) {
        //@ assume x == null;
        try {
            TimeZone.getTimeZone(x);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void setRawOffset(TimeZone z) {
        /*@ nullable */ String i = z.getID();
        z.setRawOffset(1000);
        int n = z.getRawOffset();
        /*@ nullable */ String j = z.getID();
        //-RAC@ check i == j;
        //@ check n == 1000;
    }

    public static void setID(TimeZone z) {
        int n = z.getRawOffset();
        z.setID("X");
        /*@ nullable */ String i = z.getID();
        int m = z.getRawOffset();
        //@ check i == "X" && m == n;
    }

    public static void setNullID(TimeZone z) {
        try {
            z.setID(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void useDefault(TimeZone z) {
        //-RAC@ assume z._id != null;
        TimeZone d = TimeZone.getDefault();
        TimeZone.setDefault(z);
        TimeZone e = TimeZone.getDefault();
        int n = e.getRawOffset();
        int m = z.getRawOffset();
        TimeZone.setDefault(null);
        //@ check n == m && e != z && e != d;
    }

    public static void names(TimeZone z) {
        String a = z.getDisplayName();
        String b = z.getDisplayName(true, TimeZone.SHORT);
        String c = z.getDisplayName(false, TimeZone.LONG, Locale.ROOT);
        //@ check a != null && b != null && c != null;
    }

    public static void badStyle(TimeZone z, int k) {
        //@ assume k > 1;
        try {
            z.getDisplayName(true, k);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void localeNull(TimeZone z) {
        try {
            z.getDisplayName((Locale)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void dateNull(TimeZone z) {
        try {
            z.inDaylightTime(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(TimeZone z) {
        TimeZone c = (TimeZone)z.clone();
        int n = z.getRawOffset();
        c.setRawOffset(n / 2 + 7);
        int m = z.getRawOffset();
        //@ check c != z && n == m;
    }

    public static void rules(TimeZone z, TimeZone y) {
        boolean b = z.hasSameRules(y);
        boolean c = z.hasSameRules(null);
        int n = z.getRawOffset();
        int m = y.getRawOffset();
        //@ check !c && (b ==> n == m);
    }

    public static void savings(TimeZone z) {
        boolean b = z.useDaylightTime();
        boolean o = z.observesDaylightTime();
        int n = z.getDSTSavings();
        //@ check !b ==> n == 0;
        //@ check b ==> o;
    }

    public static void ids() {
        String[] a = TimeZone.getAvailableIDs();
        String[] b = TimeZone.getAvailableIDs(0);
        //@ check a != b && a.length > 0;
    }
}
