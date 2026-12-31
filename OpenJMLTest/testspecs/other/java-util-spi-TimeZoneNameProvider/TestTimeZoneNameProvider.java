import java.util.spi.*;
import java.util.*;

public class TestTimeZoneNameProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static class Sample extends TimeZoneNameProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
        public String getDisplayName(String i, boolean d, int s, Locale l) { return "x"; }
    }
    static TimeZoneNameProvider sample() {
        return new Sample();
    }

    public static void use(TimeZoneNameProvider p) {
        try {
            /*@ nullable */ String a = p.getDisplayName("GMT", false, 0, Locale.US);
            /*@ nullable */ String b = p.getGenericDisplayName("GMT", 0, Locale.US);
            boolean c = a == null || a.length() >= 0;
            //@ check c;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }
}
