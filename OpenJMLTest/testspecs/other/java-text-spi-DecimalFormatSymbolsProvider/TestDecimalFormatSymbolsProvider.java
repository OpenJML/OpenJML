import java.text.spi.*;
import java.text.DecimalFormatSymbols;
import java.util.Locale;

public class TestDecimalFormatSymbolsProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instance(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends DecimalFormatSymbolsProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public DecimalFormatSymbols getInstance(Locale l) { return DecimalFormatSymbols.getInstance(l); }
    }

    public static void instance(DecimalFormatSymbolsProvider p) {
        DecimalFormatSymbols a = p.getInstance(Locale.US);
        //@ check a != null;
    }
}
