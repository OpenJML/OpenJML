import java.util.spi.*;
import java.util.*;

public class TestLocaleServiceProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        nullLocale(sample(), null);
        System.out.println("DONE");
    }

    static class Sample extends LocaleServiceProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
    }
    static LocaleServiceProvider sample() {
        return new Sample();
    }

    public static void use(LocaleServiceProvider p) {
        try {
            Locale[] a = p.getAvailableLocales();
            boolean b = p.isSupportedLocale(Locale.US);
            //@ check a != null;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void nullLocale(LocaleServiceProvider p, /*@ nullable */ Locale z) {
        //@ assume z == null;
        try {
            p.isSupportedLocale(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
