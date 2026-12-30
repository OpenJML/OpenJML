import java.text.*;
import java.util.Locale;

public class TestDateFormatSymbols {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        names(DateFormatSymbols.getInstance(java.util.Locale.ROOT));
        wrong_names(DateFormatSymbols.getInstance(java.util.Locale.ROOT));
        pattern(new DateFormatSymbols(), "abc");
        wrong_pattern(new DateFormatSymbols(), "abc");
        badZone(new DateFormatSymbols());
        wrong_badZone(new DateFormatSymbols());
        equality(new DateFormatSymbols());
        wrong_equality_1(new DateFormatSymbols());
        wrong_equality_2(new DateFormatSymbols());
        wrong_equality_3(new DateFormatSymbols());
        instances();
        wrong_instances_1();
        wrong_instances_2();
        wrong_instances_3();
        wrong_setIsCopy(new DateFormatSymbols(Locale.US), new String[]{ "a", "b" });
        independent(new DateFormatSymbols(Locale.US));
        zones(new DateFormatSymbols(java.util.Locale.ROOT));
        badZones(new DateFormatSymbols(java.util.Locale.ROOT));
        getSetEras(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetMonths(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetShortMonths(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetWeekdays(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetShortWeekdays(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetAmPmStrings(new DateFormatSymbols(java.util.Locale.ROOT), new String[]{ "a", "b" }, new String[]{ "c" });
        getSetPatternChars(new DateFormatSymbols(java.util.Locale.ROOT), "a", "b");
        sameHash(new DateFormatSymbols(java.util.Locale.ROOT));
        System.out.println("DONE");
    }

    public static void names(DateFormatSymbols d) {
        String[] a = d.getMonths(), b = d.getMonths();
        //@ check a != b;
        d.setMonths(a);
        d.setShortMonths(d.getShortMonths());
        d.setWeekdays(d.getWeekdays());
        d.setShortWeekdays(d.getShortWeekdays());
        d.setEras(d.getEras());
        d.setAmPmStrings(d.getAmPmStrings());
    }

    public static void pattern(DateFormatSymbols d, String s) {
        d.setLocalPatternChars(s);
        //@ check d.getLocalPatternChars() == s;
    }

    public static void badZone(DateFormatSymbols d) {
        String[][] z = { { "a" } };
        boolean thrown = false;
        try { d.setZoneStrings(z); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void equality(DateFormatSymbols d) {
        boolean b = d.equals(d);
        //@ check b;
        boolean c = d.equals(null);
        //@ check !c;
        Object k = d.clone();
        //@ check k != d;
    }

    public static void wrong_names(DateFormatSymbols d) {
        String[] a = d.getMonths(), b = d.getMonths();
        //@ check a == b;
        d.setMonths(a);
        d.setShortMonths(d.getShortMonths());
        d.setWeekdays(d.getWeekdays());
        d.setShortWeekdays(d.getShortWeekdays());
        d.setEras(d.getEras());
        d.setAmPmStrings(d.getAmPmStrings());
    }

    public static void wrong_pattern(DateFormatSymbols d, String s) {
        d.setLocalPatternChars(s);
        //@ check d.getLocalPatternChars() != s;
    }

    public static void wrong_badZone(DateFormatSymbols d) {
        String[][] z = { { "a" } };
        boolean thrown = false;
        try { d.setZoneStrings(z); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_equality_1(DateFormatSymbols d) {
        boolean b = d.equals(d);
        //@ check !b;
    }

    public static void wrong_equality_2(DateFormatSymbols d) {
        boolean b = d.equals(d);
        boolean c = d.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3(DateFormatSymbols d) {
        boolean b = d.equals(d);
        boolean c = d.equals(null);
        Object k = d.clone();
        //@ check k == d;
    }

    public static void instances() {
        DateFormatSymbols a = new DateFormatSymbols(java.util.Locale.US), b = DateFormatSymbols.getInstance();
        //@ check a != b;
        String[][] z = a.getZoneStrings(), y = a.getZoneStrings();
        //@ check z != y;
        java.util.Locale[] l = DateFormatSymbols.getAvailableLocales();
        if (l.length == 0) return;
        java.util.Locale x = l[0];
        //@ check x != null;
    }

    public static void wrong_instances_1() {
        DateFormatSymbols a = new DateFormatSymbols(java.util.Locale.US), b = DateFormatSymbols.getInstance();
        //@ check a == b;
    }

    public static void wrong_instances_2() {
        DateFormatSymbols a = new DateFormatSymbols(java.util.Locale.US), b = DateFormatSymbols.getInstance();
        String[][] z = a.getZoneStrings(), y = a.getZoneStrings();
        //@ check z == y;
    }

    public static void wrong_instances_3() {
        DateFormatSymbols a = new DateFormatSymbols(java.util.Locale.US), b = DateFormatSymbols.getInstance();
        String[][] z = a.getZoneStrings(), y = a.getZoneStrings();
        java.util.Locale[] l = DateFormatSymbols.getAvailableLocales();
        if (l.length == 0) return;
        java.util.Locale x = l[0];
        //@ check x == null;
    }

    public static void wrong_setIsCopy(DateFormatSymbols d, String[] a) {
        if (a.length < 2) return;
        d.setMonths(a);
        a[0] = "other";
        String[] c = d.getMonths();
        //@ check c[0] == a[0];
    }

    public static void independent(DateFormatSymbols d) {
        String[] a = d.getMonths();
        d.setEras(new String[]{ "x", "y" });
        String[] b = d.getMonths();
        //@ check a.length == b.length;
    }

    public static void zones(DateFormatSymbols d) {
        String[][] z = new String[][]{ { "a", "b", "c", "d", "e" } };
        d.setZoneStrings(z);
        String[][] y = d.getZoneStrings();
        //@ check y != z;
    }

    public static void badZones(DateFormatSymbols d) {
        String[][] z = new String[][]{ { "a", "b" } };
        boolean t = false;
        try { d.setZoneStrings(z); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void getSetEras(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setEras(a);
        String[] p = d.getEras();
        d.setEras(b);
        String[] q = d.getEras();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetMonths(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setMonths(a);
        String[] p = d.getMonths();
        d.setMonths(b);
        String[] q = d.getMonths();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetShortMonths(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setShortMonths(a);
        String[] p = d.getShortMonths();
        d.setShortMonths(b);
        String[] q = d.getShortMonths();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetWeekdays(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setWeekdays(a);
        String[] p = d.getWeekdays();
        d.setWeekdays(b);
        String[] q = d.getWeekdays();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetShortWeekdays(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setShortWeekdays(a);
        String[] p = d.getShortWeekdays();
        d.setShortWeekdays(b);
        String[] q = d.getShortWeekdays();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetAmPmStrings(DateFormatSymbols d, String[] a, String[] b) {
        if (a.length != 2 || b.length != 1) return;
        d.setAmPmStrings(a);
        String[] p = d.getAmPmStrings();
        d.setAmPmStrings(b);
        String[] q = d.getAmPmStrings();
        //@ check p.length == 2 & q.length == 1;
        //@ check p != a && p[1] == a[1] & q[0] == b[0];
    }

    public static void getSetPatternChars(DateFormatSymbols d, String a, String b) {
        d.setLocalPatternChars(a);
        String p = d.getLocalPatternChars();
        d.setLocalPatternChars(b);
        String q = d.getLocalPatternChars();
        //@ check p == a & q == b;
    }

    public static void sameHash(DateFormatSymbols x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
