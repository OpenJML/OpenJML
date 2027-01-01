import java.util.spi.*;
import java.util.*;

public class TestCalendarDataProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static class Sample extends CalendarDataProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
        public Locale[] getAvailableLocales() { return new Locale[]{Locale.US}; }
        public int getFirstDayOfWeek(Locale l) { return 1; }
        public int getMinimalDaysInFirstWeek(Locale l) { return 1; }
    }
    static CalendarDataProvider sample() {
        return new Sample();
    }

    public static void use(CalendarDataProvider p) {
        try {
            int a = p.getFirstDayOfWeek(Locale.US);
            int b = p.getMinimalDaysInFirstWeek(Locale.US);
            //@ check 0 <= a <= 7 && 0 <= b <= 7;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }
}
