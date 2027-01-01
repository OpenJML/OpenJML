import java.util.*;

public class TestLocaleConstructors {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        language();
        country();
        variant();
        nullLanguage(null);
        nullCountry(null);
        nullVariant(null);
        System.out.println("DONE");
    }

    public static void language() {
        Locale a = new Locale("en");
        String c = a.getCountry();
        String v = a.getVariant();
        //@ check c.isEmpty() && v.isEmpty();
    }

    public static void country() {
        Locale a = new Locale("en", "US");
        String v = a.getVariant();
        //@ check v.isEmpty();
    }

    public static void variant() {
        Locale a = new Locale("en", "US", "x");
        String v = a.getVariant();
        //@ check v != null;
    }

    public static void nullLanguage(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new Locale(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullCountry(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new Locale("en", s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullVariant(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new Locale("en", "US", s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
