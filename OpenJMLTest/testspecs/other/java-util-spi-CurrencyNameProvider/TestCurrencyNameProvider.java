import java.util.spi.*;
import java.util.*;

public class TestCurrencyNameProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        nullCode(sample(), null);
        System.out.println("DONE");
    }

    static class Sample extends CurrencyNameProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
        public String getSymbol(String c, Locale l) { return "$"; }
    }
    static CurrencyNameProvider sample() {
        return new Sample();
    }

    public static void use(CurrencyNameProvider p) {
        try {
            /*@ nullable */ String a = p.getSymbol("USD", Locale.US);
            /*@ nullable */ String b = p.getDisplayName("USD", Locale.US);
            boolean c = a == null || a.length() >= 0;
            //@ check c;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void nullCode(CurrencyNameProvider p, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            p.getDisplayName(z, Locale.US);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
