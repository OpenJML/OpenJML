import java.text.spi.*;
import java.text.DateFormat;
import java.util.Locale;

public class TestDateFormatProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instances(new Provider(), DateFormat.SHORT);
        badStyle1(new Provider());
        badStyle2(new Provider());
        badStyle3(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends DateFormatProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public DateFormat getTimeInstance(int s, Locale l) { return DateFormat.getTimeInstance(s, l); }
        @org.jmlspecs.annotation.SkipEsc public DateFormat getDateInstance(int s, Locale l) { return DateFormat.getDateInstance(s, l); }
        @org.jmlspecs.annotation.SkipEsc public DateFormat getDateTimeInstance(int s, int t, Locale l) { return DateFormat.getDateTimeInstance(s, t, l); }
    }

    public static void instances(DateFormatProvider p, int style) {
        if (style < DateFormat.FULL || style > DateFormat.SHORT) return;
        DateFormat a = p.getTimeInstance(style, Locale.US), b = p.getDateInstance(style, Locale.US);
        DateFormat c = p.getDateTimeInstance(DateFormat.FULL, style, Locale.US);
        //@ check a != null & b != null & c != null;
    }

    public static void badStyle1(DateFormatProvider p) {
        boolean thrown = false;
        try { p.getTimeInstance(4, Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badStyle2(DateFormatProvider p) {
        boolean thrown = false;
        try { p.getDateInstance(-1, Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badStyle3(DateFormatProvider p) {
        boolean thrown = false;
        try { p.getDateTimeInstance(4, 0, Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }
}
