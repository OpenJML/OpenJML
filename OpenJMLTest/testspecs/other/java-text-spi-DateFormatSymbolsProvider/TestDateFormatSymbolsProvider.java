import java.text.spi.*;
import java.text.DateFormatSymbols;
import java.util.Locale;

public class TestDateFormatSymbolsProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instance(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends DateFormatSymbolsProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public DateFormatSymbols getInstance(Locale l) { return DateFormatSymbols.getInstance(l); }
    }

    public static void instance(DateFormatSymbolsProvider p) {
        DateFormatSymbols a = p.getInstance(Locale.US);
        //@ check a != null;
    }
}
