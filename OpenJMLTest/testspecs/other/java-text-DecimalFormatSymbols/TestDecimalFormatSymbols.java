import java.text.*;
import java.util.Locale;

public class TestDecimalFormatSymbols {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(Locale.ROOT);
        wrong_construct_1(Locale.ROOT);
        wrong_construct_2(Locale.ROOT);
        wrong_construct_3(Locale.ROOT);
        chars(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_1(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_2(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_3(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_4(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_5(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_6(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_7(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_8(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_9(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        wrong_chars_10(new DecimalFormatSymbols(java.util.Locale.ROOT), 'q');
        separate(new DecimalFormatSymbols(java.util.Locale.ROOT));
        wrong_separate_1(new DecimalFormatSymbols(java.util.Locale.ROOT));
        wrong_separate_2(new DecimalFormatSymbols(java.util.Locale.ROOT));
        strings(new DecimalFormatSymbols(java.util.Locale.ROOT), "s");
        wrong_strings_1(new DecimalFormatSymbols(java.util.Locale.ROOT), "s");
        wrong_strings_2(new DecimalFormatSymbols(java.util.Locale.ROOT), "s");
        wrong_strings_3(new DecimalFormatSymbols(java.util.Locale.ROOT), "s");
        currency(new DecimalFormatSymbols(java.util.Locale.ROOT), java.util.Currency.getInstance("USD"));
        wrong_currency_1(new DecimalFormatSymbols(java.util.Locale.ROOT), java.util.Currency.getInstance("USD"));
        wrong_currency_2(new DecimalFormatSymbols(java.util.Locale.ROOT), java.util.Currency.getInstance("USD"));
        wrong_currency_3(new DecimalFormatSymbols(java.util.Locale.ROOT), java.util.Currency.getInstance("USD"));
        equality(new DecimalFormatSymbols(java.util.Locale.ROOT));
        wrong_equality_1(new DecimalFormatSymbols(java.util.Locale.ROOT));
        wrong_equality_2(new DecimalFormatSymbols(java.util.Locale.ROOT));
        wrong_equality_3(new DecimalFormatSymbols(java.util.Locale.ROOT));
        defaultLocale();
        wrong_defaultLocale();
        System.out.println("DONE");
    }

    public static void construct(Locale l) {
        DecimalFormatSymbols d = new DecimalFormatSymbols(l);
        //@ check d.getLocale() == l;
        DecimalFormatSymbols e = DecimalFormatSymbols.getInstance(), f = DecimalFormatSymbols.getInstance(l);
        //@ check e != f;
        Locale[] a = DecimalFormatSymbols.getAvailableLocales();
        //@ check a != null;
    }

    public static void chars(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        //@ check d.getZeroDigit() == c;
        d.setGroupingSeparator(c);
        //@ check d.getGroupingSeparator() == c;
        d.setDecimalSeparator(c);
        //@ check d.getDecimalSeparator() == c;
        d.setPerMill(c);
        //@ check d.getPerMill() == c;
        d.setPercent(c);
        //@ check d.getPercent() == c;
        d.setDigit(c);
        //@ check d.getDigit() == c;
        d.setPatternSeparator(c);
        //@ check d.getPatternSeparator() == c;
        d.setMinusSign(c);
        //@ check d.getMinusSign() == c;
        d.setMonetaryDecimalSeparator(c);
        //@ check d.getMonetaryDecimalSeparator() == c;
        d.setMonetaryGroupingSeparator(c);
        //@ check d.getMonetaryGroupingSeparator() == c;
    }

    public static void separate(DecimalFormatSymbols d) {
        d.setPercent('p');
        d.setDigit('d');
        //@ check d.getPercent() == 'p';
        //@ check d.getDigit() == 'd';
    }

    public static void strings(DecimalFormatSymbols d, String s) {
        d.setInfinity(s);
        //@ check d.getInfinity() == s;
        d.setNaN(s);
        //@ check d.getNaN() == s;
        d.setExponentSeparator(s);
        //@ check d.getExponentSeparator() == s;
    }

    public static void currency(DecimalFormatSymbols d, java.util.Currency u) {
        d.setPercent('p');
        d.setCurrency(u);
        String s = d.getInternationalCurrencySymbol();
        //@ check s != null;
        d.setCurrencySymbol("$");
        s = d.getCurrencySymbol();
        //@ check s != null;
        d.setInternationalCurrencySymbol("EUR");
        /*@ nullable */ java.util.Currency c = d.getCurrency();
        //@ check d.getPercent() == 'p';
    }

    public static void equality(DecimalFormatSymbols d) {
        boolean b = d.equals(d);
        //@ check b;
        boolean c = d.equals(null);
        //@ check !c;
        Object k = d.clone();
        //@ check k != d;
    }

    public static void wrong_construct_1(Locale l) {
        DecimalFormatSymbols d = new DecimalFormatSymbols(l);
        //@ check d.getLocale() != l;
    }

    public static void wrong_construct_2(Locale l) {
        DecimalFormatSymbols e = DecimalFormatSymbols.getInstance(), f = DecimalFormatSymbols.getInstance(l);
        //@ check e == f;
    }

    public static void wrong_construct_3(Locale l) {
        DecimalFormatSymbols e = DecimalFormatSymbols.getInstance(), f = DecimalFormatSymbols.getInstance(l);
        Locale[] a = DecimalFormatSymbols.getAvailableLocales();
        //@ check a == null;
    }

    public static void wrong_chars_1(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        //@ check d.getZeroDigit() != c;
    }

    public static void wrong_chars_2(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        //@ check d.getGroupingSeparator() != c;
    }

    public static void wrong_chars_3(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        //@ check d.getDecimalSeparator() != c;
    }

    public static void wrong_chars_4(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        //@ check d.getPerMill() != c;
    }

    public static void wrong_chars_5(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        //@ check d.getPercent() != c;
    }

    public static void wrong_chars_6(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        d.setDigit(c);
        //@ check d.getDigit() != c;
    }

    public static void wrong_chars_7(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        d.setDigit(c);
        d.setPatternSeparator(c);
        //@ check d.getPatternSeparator() != c;
    }

    public static void wrong_chars_8(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        d.setDigit(c);
        d.setPatternSeparator(c);
        d.setMinusSign(c);
        //@ check d.getMinusSign() != c;
    }

    public static void wrong_chars_9(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        d.setDigit(c);
        d.setPatternSeparator(c);
        d.setMinusSign(c);
        d.setMonetaryDecimalSeparator(c);
        //@ check d.getMonetaryDecimalSeparator() != c;
    }

    public static void wrong_chars_10(DecimalFormatSymbols d, char c) {
        d.setZeroDigit(c);
        d.setGroupingSeparator(c);
        d.setDecimalSeparator(c);
        d.setPerMill(c);
        d.setPercent(c);
        d.setDigit(c);
        d.setPatternSeparator(c);
        d.setMinusSign(c);
        d.setMonetaryDecimalSeparator(c);
        d.setMonetaryGroupingSeparator(c);
        //@ check d.getMonetaryGroupingSeparator() != c;
    }

    public static void wrong_separate_1(DecimalFormatSymbols d) {
        d.setPercent('p');
        d.setDigit('d');
        //@ check !(d.getPercent() == 'p');
    }

    public static void wrong_separate_2(DecimalFormatSymbols d) {
        d.setPercent('p');
        d.setDigit('d');
        //@ check !(d.getDigit() == 'd');
    }

    public static void wrong_strings_1(DecimalFormatSymbols d, String s) {
        d.setInfinity(s);
        //@ check d.getInfinity() != s;
    }

    public static void wrong_strings_2(DecimalFormatSymbols d, String s) {
        d.setInfinity(s);
        d.setNaN(s);
        //@ check d.getNaN() != s;
    }

    public static void wrong_strings_3(DecimalFormatSymbols d, String s) {
        d.setInfinity(s);
        d.setNaN(s);
        d.setExponentSeparator(s);
        //@ check d.getExponentSeparator() != s;
    }

    public static void wrong_currency_1(DecimalFormatSymbols d, java.util.Currency u) {
        d.setPercent('p');
        d.setCurrency(u);
        String s = d.getInternationalCurrencySymbol();
        //@ check s == null;
    }

    public static void wrong_currency_2(DecimalFormatSymbols d, java.util.Currency u) {
        d.setPercent('p');
        d.setCurrency(u);
        String s = d.getInternationalCurrencySymbol();
        d.setCurrencySymbol("$");
        s = d.getCurrencySymbol();
        //@ check s == null;
    }

    public static void wrong_currency_3(DecimalFormatSymbols d, java.util.Currency u) {
        d.setPercent('p');
        d.setCurrency(u);
        String s = d.getInternationalCurrencySymbol();
        d.setCurrencySymbol("$");
        s = d.getCurrencySymbol();
        d.setInternationalCurrencySymbol("EUR");
        /*@ nullable */ java.util.Currency c = d.getCurrency();
        //@ check !(d.getPercent() == 'p');
    }

    public static void wrong_equality_1(DecimalFormatSymbols d) {
        boolean b = d.equals(d);
        //@ check !b;
    }

    public static void wrong_equality_2(DecimalFormatSymbols d) {
        boolean b = d.equals(d);
        boolean c = d.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3(DecimalFormatSymbols d) {
        boolean b = d.equals(d);
        boolean c = d.equals(null);
        Object k = d.clone();
        //@ check k == d;
    }

    public static void defaultLocale() {
        DecimalFormatSymbols s = new DecimalFormatSymbols();
        s.setZeroDigit('x');
        char c = s.getZeroDigit();
        //@ check c == 'x';
    }

    public static void wrong_defaultLocale() {
        DecimalFormatSymbols s = new DecimalFormatSymbols();
        s.setZeroDigit('x');
        char c = s.getZeroDigit();
        //@ check !(c == 'x');
    }
}
