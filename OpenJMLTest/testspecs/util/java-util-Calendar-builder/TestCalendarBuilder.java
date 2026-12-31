import java.util.*;

public class TestCalendarBuilder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ofInstant(1000L);
        fieldAfterInstant();
        instantAfterField();
        dateAfterInstant();
        weekDate();
        badField(17);
        oddFields();
        badFields();
        zoneNull(new Calendar.Builder());
        localeNull(new Calendar.Builder());
        typeNull(new Calendar.Builder());
        instantNull(new Calendar.Builder());
        badWeek(new Calendar.Builder());
        week(new Calendar.Builder());
        type(new Calendar.Builder());
        System.out.println("DONE");
    }

    public static void ofInstant(long i) {
        Calendar.Builder b = new Calendar.Builder();
        Calendar.Builder a = b.setInstant(i);
        //@ check a == b;
        try {
            Calendar c = b.setTimeZone(TimeZone.getTimeZone("UTC")).build();
            long m = c.getTimeInMillis();
            //@ check m == i;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void fieldAfterInstant() {
        Calendar.Builder b = new Calendar.Builder().setInstant(5L);
        try {
            b.set(Calendar.YEAR, 2000);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void instantAfterField() {
        Calendar.Builder b = new Calendar.Builder().setDate(2000, 1, 1);
        try {
            b.setInstant(5L);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void dateAfterInstant() {
        Calendar.Builder b = new Calendar.Builder().setInstant(new Date(7L));
        try {
            b.setDate(2000, 1, 1);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void weekDate() {
        Calendar.Builder b = new Calendar.Builder().setInstant(5L).setWeekDate(2000, 1, 1);
        b.setTimeOfDay(1, 2, 3).setTimeOfDay(1, 2, 3, 4).setFields(Calendar.YEAR, 2000);
        //-RAC@ check b._fieldsSet;
    }

    public static void badField(int f) {
        //@ assume f >= Calendar.FIELD_COUNT;
        Calendar.Builder b = new Calendar.Builder();
        try {
            b.set(f, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void oddFields() {
        Calendar.Builder b = new Calendar.Builder();
        try {
            b.setFields(1, 2, 3);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badFields() {
        Calendar.Builder b = new Calendar.Builder();
        try {
            b.setFields(1, 2, -1, 3);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void zoneNull(Calendar.Builder b) {
        try {
            b.setTimeZone(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void localeNull(Calendar.Builder b) {
        try {
            b.setLocale(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void typeNull(Calendar.Builder b) {
        try {
            b.setCalendarType(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void instantNull(Calendar.Builder b) {
        //-RAC@ assume !b._fieldsSet;
        try {
            b.setInstant((Date)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badWeek(Calendar.Builder b) {
        try {
            b.setWeekDefinition(0, 1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void week(Calendar.Builder b) {
        Calendar.Builder c = b.setWeekDefinition(1, 7).setLenient(false).setLocale(Locale.ROOT);
        //@ check b == c;
    }

    public static void type(Calendar.Builder b) {
        try {
            Calendar.Builder c = b.setCalendarType("gregory");
            //@ check b == c;
        } catch (IllegalArgumentException | IllegalStateException e) {
        }
    }
}
