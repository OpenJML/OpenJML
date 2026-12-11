import java.time.DayOfWeek;
import java.time.Month;
import java.time.temporal.ChronoField;
import java.time.temporal.TemporalAccessor;

public class TestChronoField {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants();
        timeBased();
        wrong_timeBased();
        dateBased();
        wrong_dateBased();
        supportedBy(DayOfWeek.MONDAY);
        wrong_supportedBy(DayOfWeek.MONDAY);
        supportedBy(Month.MAY);
        wrong_supportedBy(Month.MAY);
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check ChronoField.NANO_OF_SECOND.ordinal() == 0 && ChronoField.OFFSET_SECONDS.ordinal() == 29;
        //@ check ChronoField.DAY_OF_WEEK != ChronoField.MONTH_OF_YEAR;
    }

    public static void timeBased() {
        //@ check ChronoField.NANO_OF_SECOND.isTimeBased() && !ChronoField.NANO_OF_SECOND.isDateBased();
        //@ check ChronoField.AMPM_OF_DAY.isTimeBased();
    }

    public static void dateBased() {
        //@ check ChronoField.DAY_OF_WEEK.isDateBased() && !ChronoField.DAY_OF_WEEK.isTimeBased();
        //@ check ChronoField.ERA.isDateBased() && ChronoField.YEAR.isDateBased();
        //@ check !ChronoField.INSTANT_SECONDS.isDateBased() && !ChronoField.INSTANT_SECONDS.isTimeBased();
    }

    // isSupportedBy is specified as the accessor's own isSupported (through TemporalAccessor; cf. #1143)
    public static void supportedBy(TemporalAccessor t) {
        boolean b = ChronoField.DAY_OF_WEEK.isSupportedBy(t);
        //@ check b == t.isSupported(ChronoField.DAY_OF_WEEK);
    }

    public static void wrong_constants() {
        //@ check !(ChronoField.NANO_OF_SECOND.ordinal() == 0 && ChronoField.OFFSET_SECONDS.ordinal() == 29);
        //@ check ChronoField.DAY_OF_WEEK == ChronoField.MONTH_OF_YEAR;
    }

    public static void wrong_timeBased() {
        //@ check !(ChronoField.NANO_OF_SECOND.isTimeBased() && !ChronoField.NANO_OF_SECOND.isDateBased());
        //@ check !ChronoField.AMPM_OF_DAY.isTimeBased();
    }

    public static void wrong_dateBased() {
        //@ check !(ChronoField.DAY_OF_WEEK.isDateBased() && !ChronoField.DAY_OF_WEEK.isTimeBased());
        //@ check !(ChronoField.ERA.isDateBased() && ChronoField.YEAR.isDateBased());
        //@ check !(!ChronoField.INSTANT_SECONDS.isDateBased() && !ChronoField.INSTANT_SECONDS.isTimeBased());
    }

    public static void wrong_supportedBy(TemporalAccessor t) {
        boolean b = ChronoField.DAY_OF_WEEK.isSupportedBy(t);
        //@ check b != t.isSupported(ChronoField.DAY_OF_WEEK);
    }
}
