import java.util.spi.*;
import java.util.*;

public class TestCalendarNameProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static class Sample extends CalendarNameProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
        public String getDisplayName(String t, int f, int v, int s, Locale l) { return "x"; }
        public Map<String, Integer> getDisplayNames(String t, int f, int s, Locale l) { return new HashMap<String, Integer>(); }
    }
    static CalendarNameProvider sample() {
        return new Sample();
    }

    public static void use(CalendarNameProvider p) {
        try {
            /*@ nullable */ String a = p.getDisplayName("gregory", Calendar.MONTH, 1, 1, Locale.US);
            /*@ nullable */ Map<String, Integer> b = p.getDisplayNames("gregory", Calendar.MONTH, 1, Locale.US);
            boolean c = a == null || a.length() >= 0;
            //@ check c;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }
}
