import java.util.spi.*;
import java.util.*;

public class TestLocaleNameProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static class Sample extends LocaleNameProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
        public String getDisplayLanguage(String c, Locale l) { return "x"; }
        public String getDisplayCountry(String c, Locale l) { return "x"; }
        public String getDisplayVariant(String c, Locale l) { return "x"; }
    }
    static LocaleNameProvider sample() {
        return new Sample();
    }

    public static void use(LocaleNameProvider p) {
        try {
            /*@ nullable */ String a = p.getDisplayLanguage("en", Locale.US);
            /*@ nullable */ String b = p.getDisplayCountry("US", Locale.US);
            p.getDisplayVariant("x", Locale.US);
            p.getDisplayScript("Latn", Locale.US);
            p.getDisplayUnicodeExtensionKey("ca", Locale.US);
            p.getDisplayUnicodeExtensionType("buddhist", "ca", Locale.US);
            boolean c = a == null || a.length() >= 0;
            //@ check c;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }
}
