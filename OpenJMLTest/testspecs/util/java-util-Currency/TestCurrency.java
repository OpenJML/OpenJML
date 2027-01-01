import java.util.*;

public class TestCurrency {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ofCode("EUR");
        badCode();
        nullCode(null);
        nullLocale(null);
        ofLocale(Locale.US);
        queries(Currency.getInstance("USD"));
        names(Currency.getInstance("USD"), Locale.US);
        symbolNull(Currency.getInstance("USD"), null);
        nameNull(Currency.getInstance("USD"), null);
        available();
        System.out.println("DONE");
    }

    public static void ofCode(String s) {
        //@ assume s.length() == 3;
        try {
            Currency c = Currency.getInstance(s);
            boolean b = c.getCurrencyCode().equals(s);
            //@ check b;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badCode() {
        try {
            Currency.getInstance("EU");
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullCode(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            Currency.getInstance(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullLocale(/*@ nullable */ Locale s) {
        //@ assume s == null;
        try {
            Currency.getInstance(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofLocale(Locale s) {
        try {
            /*@ nullable */ Currency c = Currency.getInstance(s);
            //@ check c != null ==> c.getCurrencyCode().length() == 3;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void queries(Currency c) {
        int a = c.getDefaultFractionDigits();
        int b = c.getNumericCode();
        String d = c.getNumericCodeAsString();
        String e = c.toString();
        //@ check a >= -1 && 0 <= b && b <= 999 && d.length() == 3 && e == c.getCurrencyCode();
    }

    public static void names(Currency c, Locale s) {
        String a = c.getSymbol();
        String b = c.getSymbol(s);
        String d = c.getDisplayName();
        String e = c.getDisplayName(s);
        //@ check a != null && b != null && d != null && e != null;
    }

    public static void symbolNull(Currency c, /*@ nullable */ Locale s) {
        //@ assume s == null;
        try {
            c.getSymbol(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nameNull(Currency c, /*@ nullable */ Locale s) {
        //@ assume s == null;
        try {
            c.getDisplayName(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void available() {
        Set<Currency> s = Currency.getAvailableCurrencies();
        boolean b = s.isEmpty();
        //@ check !b;
    }
}
