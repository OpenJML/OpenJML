import java.text.spi.*;
import java.text.NumberFormat;
import java.util.Locale;

public class TestNumberFormatProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instances(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends NumberFormatProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public NumberFormat getCurrencyInstance(Locale l) { return NumberFormat.getCurrencyInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public NumberFormat getIntegerInstance(Locale l) { return NumberFormat.getIntegerInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public NumberFormat getNumberInstance(Locale l) { return NumberFormat.getNumberInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public NumberFormat getPercentInstance(Locale l) { return NumberFormat.getPercentInstance(l); }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        compact(null);
    }

    public static void instances(NumberFormatProvider p) {
        NumberFormat a = p.getCurrencyInstance(Locale.US), b = p.getIntegerInstance(Locale.US);
        NumberFormat c = p.getNumberInstance(Locale.US), d = p.getPercentInstance(Locale.US);
        //@ check a != null & b != null & c != null & d != null;
    }

    public static void compact(NumberFormatProvider p) {
        NumberFormat a = p.getCompactNumberInstance(Locale.US, NumberFormat.Style.SHORT);
        //@ check a != null;
    }
}
