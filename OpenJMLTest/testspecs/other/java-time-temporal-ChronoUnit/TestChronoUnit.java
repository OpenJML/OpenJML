import java.time.temporal.ChronoUnit;

public class TestChronoUnit {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants();
        timeBased();
        wrong_timeBased();
        dateBased();
        wrong_dateBased();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check ChronoUnit.NANOS != ChronoUnit.SECONDS && ChronoUnit.DAYS != ChronoUnit.FOREVER;
        //@ check ChronoUnit.NANOS.ordinal() == 0 && ChronoUnit.FOREVER.ordinal() == 15;
    }

    public static void timeBased() {
        //@ check ChronoUnit.NANOS.isTimeBased() && !ChronoUnit.NANOS.isDateBased() && !ChronoUnit.NANOS.isDurationEstimated();
        //@ check ChronoUnit.HALF_DAYS.isTimeBased() && !ChronoUnit.HALF_DAYS.isDurationEstimated();
    }

    public static void dateBased() {
        //@ check ChronoUnit.DAYS.isDateBased() && !ChronoUnit.DAYS.isTimeBased() && ChronoUnit.DAYS.isDurationEstimated();
        //@ check ChronoUnit.MILLENNIA.isDateBased() && ChronoUnit.ERAS.isDateBased();
        //@ check !ChronoUnit.FOREVER.isDateBased() && !ChronoUnit.FOREVER.isTimeBased() && ChronoUnit.FOREVER.isDurationEstimated();
    }

    public static void wrong_constants() {
        //@ check !(ChronoUnit.NANOS != ChronoUnit.SECONDS && ChronoUnit.DAYS != ChronoUnit.FOREVER);
        //@ check !(ChronoUnit.NANOS.ordinal() == 0 && ChronoUnit.FOREVER.ordinal() == 15);
    }

    public static void wrong_timeBased() {
        //@ check !(ChronoUnit.NANOS.isTimeBased() && !ChronoUnit.NANOS.isDateBased() && !ChronoUnit.NANOS.isDurationEstimated());
        //@ check !(ChronoUnit.HALF_DAYS.isTimeBased() && !ChronoUnit.HALF_DAYS.isDurationEstimated());
    }

    public static void wrong_dateBased() {
        //@ check !(ChronoUnit.DAYS.isDateBased() && !ChronoUnit.DAYS.isTimeBased() && ChronoUnit.DAYS.isDurationEstimated());
        //@ check !(ChronoUnit.MILLENNIA.isDateBased() && ChronoUnit.ERAS.isDateBased());
        //@ check !(!ChronoUnit.FOREVER.isDateBased() && !ChronoUnit.FOREVER.isTimeBased() && ChronoUnit.FOREVER.isDurationEstimated());
    }
}
