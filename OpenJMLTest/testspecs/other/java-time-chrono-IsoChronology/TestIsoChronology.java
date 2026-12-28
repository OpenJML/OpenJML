import java.time.chrono.IsoChronology;

public class TestIsoChronology {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        leap();
        wrong_leap_1();
        wrong_leap_2();
        wrong_leap_3();
        System.out.println("DONE");
    }

    public static void leap() {
        IsoChronology c = IsoChronology.INSTANCE;
        //@ check c.isLeapYear(2024) && !c.isLeapYear(2023);
        //@ check !c.isLeapYear(1900) && c.isLeapYear(2000);
        //@ check c.isLeapYear(-4) && !c.isLeapYear(-1);
    }

    public static void wrong_leap_1() {
        IsoChronology c = IsoChronology.INSTANCE;
        //@ check !(c.isLeapYear(2024) && !c.isLeapYear(2023));
    }

    public static void wrong_leap_2() {
        IsoChronology c = IsoChronology.INSTANCE;
        //@ check !(!c.isLeapYear(1900) && c.isLeapYear(2000));
    }

    public static void wrong_leap_3() {
        IsoChronology c = IsoChronology.INSTANCE;
        //@ check !(c.isLeapYear(-4) && !c.isLeapYear(-1));
    }
}
