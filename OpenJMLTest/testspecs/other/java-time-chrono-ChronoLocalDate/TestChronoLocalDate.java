import java.time.LocalDate;
import java.time.chrono.ChronoLocalDate;

// The ChronoLocalDate comparisons agree with the epoch day; these tests call them through the interface type.
public class TestChronoLocalDate {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ChronoLocalDate a = LocalDate.of(2024, 5, 10);
        ChronoLocalDate b = LocalDate.of(2024, 6, 1);
        order(a, b);
        wrong_order(a, b);
        order(b, a);
        wrong_order(b, a);
        order(a, a);
        wrong_order(a, a);
        equality(a, LocalDate.of(2024, 5, 10));
        wrong_equality(a, LocalDate.of(2024, 5, 10));
        equality(a, b);
        wrong_equality(a, b);
        equality(a, "x");
        wrong_equality(a, "x");
        lengths(a);
        wrong_lengths(a);
        System.out.println("DONE");
    }

    public static void order(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check after == (x.toEpochDay() > y.toEpochDay());
        //@ check before == (x.toEpochDay() < y.toEpochDay());
        //@ check same == (x.toEpochDay() == y.toEpochDay());
        //@ check after || before || same;
        int c = x.compareTo(y);
        //@ check before ==> c < 0;
        //@ check after ==> c > 0;
    }

    public static void equality(ChronoLocalDate x, Object o) {
        boolean e = x.equals(o);
        //@ check e ==> o instanceof ChronoLocalDate && x.toEpochDay() == ((ChronoLocalDate)o).toEpochDay();
        boolean n = x.equals(null);
        //@ check !n;
    }

    public static void lengths(ChronoLocalDate x) {
        int m = x.lengthOfMonth();
        int y = x.lengthOfYear();
        //@ check m > 0 && y > 0;
        //@ check x.toEpochDay() == x.toEpochDay();
    }

    public static void wrong_order(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check !(after == (x.toEpochDay() > y.toEpochDay()));
        //@ check !(before == (x.toEpochDay() < y.toEpochDay()));
        //@ check !(same == (x.toEpochDay() == y.toEpochDay()));
        //@ check !(after || before || same);
        int c = x.compareTo(y);
        //@ check !(before ==> c < 0);
        //@ check !(after ==> c > 0);
    }

    public static void wrong_equality(ChronoLocalDate x, Object o) {
        boolean e = x.equals(o);
        //@ check !(e ==> o instanceof ChronoLocalDate && x.toEpochDay() == ((ChronoLocalDate)o).toEpochDay());
        boolean n = x.equals(null);
        //@ check n;
    }

    public static void wrong_lengths(ChronoLocalDate x) {
        int m = x.lengthOfMonth();
        int y = x.lengthOfYear();
        //@ check !(m > 0 && y > 0);
        //@ check x.toEpochDay() != x.toEpochDay();
    }
}
