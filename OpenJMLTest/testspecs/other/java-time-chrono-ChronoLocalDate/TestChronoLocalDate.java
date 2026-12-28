import java.time.LocalDate;
import java.time.chrono.ChronoLocalDate;

// The ChronoLocalDate comparisons agree with the epoch day; these tests call them through the interface type.
public class TestChronoLocalDate {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ChronoLocalDate a = LocalDate.of(2024, 5, 10);
        ChronoLocalDate b = LocalDate.of(2024, 6, 1);
        order(a, b);
        wrong_order_1(a, b);
        wrong_order_2(a, b);
        wrong_order_3(a, b);
        wrong_order_4(a, b);
        wrong_order_5(a, b);
        wrong_order_6(a, b);
        order(b, a);
        wrong_order_1(b, a);
        wrong_order_2(b, a);
        wrong_order_3(b, a);
        wrong_order_4(b, a);
        wrong_order_5(b, a);
        wrong_order_6(b, a);
        order(a, a);
        wrong_order_1(a, a);
        wrong_order_2(a, a);
        wrong_order_3(a, a);
        wrong_order_4(a, a);
        wrong_order_5(a, a);
        wrong_order_6(a, a);
        equality(a, LocalDate.of(2024, 5, 10));
        wrong_equality_1(a, LocalDate.of(2024, 5, 10));
        wrong_equality_2(a, LocalDate.of(2024, 5, 10));
        equality(a, b);
        wrong_equality_1(a, b);
        wrong_equality_2(a, b);
        equality(a, "x");
        wrong_equality_1(a, "x");
        wrong_equality_2(a, "x");
        lengths(a);
        wrong_lengths_1(a);
        wrong_lengths_2(a);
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

    public static void wrong_order_1(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check !(after == (x.toEpochDay() > y.toEpochDay()));
    }

    public static void wrong_order_2(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check !(before == (x.toEpochDay() < y.toEpochDay()));
    }

    public static void wrong_order_3(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check !(same == (x.toEpochDay() == y.toEpochDay()));
    }

    public static void wrong_order_4(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        //@ check !(after || before || same);
    }

    public static void wrong_order_5(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        int c = x.compareTo(y);
        //@ check !(before ==> c < 0);
    }

    public static void wrong_order_6(ChronoLocalDate x, ChronoLocalDate y) {
        boolean after = x.isAfter(y);
        boolean before = x.isBefore(y);
        boolean same = x.isEqual(y);
        int c = x.compareTo(y);
        //@ check !(after ==> c > 0);
    }

    public static void wrong_equality_1(ChronoLocalDate x, Object o) {
        boolean e = x.equals(o);
        //@ check !(e ==> o instanceof ChronoLocalDate && x.toEpochDay() == ((ChronoLocalDate)o).toEpochDay());
    }

    public static void wrong_equality_2(ChronoLocalDate x, Object o) {
        boolean e = x.equals(o);
        boolean n = x.equals(null);
        //@ check n;
    }

    public static void wrong_lengths_1(ChronoLocalDate x) {
        int m = x.lengthOfMonth();
        int y = x.lengthOfYear();
        //@ check !(m > 0 && y > 0);
    }

    public static void wrong_lengths_2(ChronoLocalDate x) {
        int m = x.lengthOfMonth();
        int y = x.lengthOfYear();
        //@ check x.toEpochDay() != x.toEpochDay();
    }
}
