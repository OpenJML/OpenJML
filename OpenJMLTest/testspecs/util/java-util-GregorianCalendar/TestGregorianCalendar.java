import java.util.*;

public class TestGregorianCalendar {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        constructZone(TimeZone.getDefault());
        wrong_constructZone(TimeZone.getDefault());
        System.out.println("DONE");
    }

    // The invariants of GregorianCalendar and Calendar are well-defined
    public static void construct() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g != null;
    }

    public static void wrong_construct() {
        GregorianCalendar g = new GregorianCalendar();
        //@ check g == null; // ERROR
    }

    public static void constructZone(TimeZone zone) {
        GregorianCalendar g = new GregorianCalendar(zone);
        //@ check g != null;
    }

    public static void wrong_constructZone(TimeZone zone) {
        GregorianCalendar g = new GregorianCalendar(zone);
        //@ check g == null; // ERROR
    }
}
