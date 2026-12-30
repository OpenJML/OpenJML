import java.text.*;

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
}
