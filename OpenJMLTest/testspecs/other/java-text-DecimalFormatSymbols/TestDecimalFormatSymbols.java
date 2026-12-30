import java.text.*;
import java.util.Locale;
import java.util.*;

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
        getSetCurrency(new DecimalFormatSymbols(Locale.US), Currency.getInstance("EUR"), Currency.getInstance("JPY"));
        getSetCurrencySymbol(new DecimalFormatSymbols(Locale.US), "x");
        getSetCode(new DecimalFormatSymbols(Locale.US));
        wrong_codeKeepsSymbol(new DecimalFormatSymbols(Locale.US));
        wrong_currencyKeepsCode(new DecimalFormatSymbols(Locale.US), Currency.getInstance("EUR"));
        getSetZeroDigit(new DecimalFormatSymbols(), 'a', 'b');
        getSetGroupingSeparator(new DecimalFormatSymbols(), 'a', 'b');
        getSetDecimalSeparator(new DecimalFormatSymbols(), 'a', 'b');
        getSetPerMill(new DecimalFormatSymbols(), 'a', 'b');
        getSetPercent(new DecimalFormatSymbols(), 'a', 'b');
        getSetDigit(new DecimalFormatSymbols(), 'a', 'b');
        getSetPatternSeparator(new DecimalFormatSymbols(), 'a', 'b');
        getSetMinusSign(new DecimalFormatSymbols(), 'a', 'b');
        getSetMonetaryDecimalSeparator(new DecimalFormatSymbols(), 'a', 'b');
        getSetMonetaryGroupingSeparator(new DecimalFormatSymbols(), 'a', 'b');
        getSetInfinity(new DecimalFormatSymbols(), "a", "b");
        getSetNaN(new DecimalFormatSymbols(), "a", "b");
        getSetExponentSeparator(new DecimalFormatSymbols(), "a", "b");
        sameHash(new DecimalFormatSymbols(java.util.Locale.ROOT));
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

    public static void getSetCurrency(DecimalFormatSymbols d, Currency u, Currency v) {
        d.setCurrency(u);
        /*@ nullable */ Currency a = d.getCurrency();
        d.setCurrency(v);
        /*@ nullable */ Currency b = d.getCurrency();
        //@ check a == u & b == v;
    }

    public static void getSetCurrencySymbol(DecimalFormatSymbols d, String s) {
        /*@ nullable */ Currency u = d.getCurrency();
        d.setCurrencySymbol(s);
        String a = d.getCurrencySymbol();
        /*@ nullable */ Currency v = d.getCurrency();
        d.setCurrencySymbol("y");
        String b = d.getCurrencySymbol();
        //@ check a == s & b == "y" & u == v;
    }

    public static void getSetCode(DecimalFormatSymbols d) {
        d.setInternationalCurrencySymbol("CHF");
        String a = d.getInternationalCurrencySymbol();
        d.setInternationalCurrencySymbol("none");
        String b = d.getInternationalCurrencySymbol();
        //@ check a == "CHF" & b == "none";
    }

    public static void wrong_codeKeepsSymbol(DecimalFormatSymbols d) {
        String a = d.getCurrencySymbol();
        d.setInternationalCurrencySymbol("JPY");
        String b = d.getCurrencySymbol();
        //@ check a == b;
    }

    public static void wrong_currencyKeepsCode(DecimalFormatSymbols d, Currency u) {
        String a = d.getInternationalCurrencySymbol();
        d.setCurrency(u);
        String b = d.getInternationalCurrencySymbol();
        //@ check a == b;
    }

    public static void getSetZeroDigit(DecimalFormatSymbols x, char a, char b) {
        char p = x.getZeroDigit();
        x.setZeroDigit(a);
        char q = x.getZeroDigit();
        x.setZeroDigit(b);
        char r = x.getZeroDigit();
        x.setZeroDigit(q);
        char s = x.getZeroDigit();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetGroupingSeparator(DecimalFormatSymbols x, char a, char b) {
        char p = x.getGroupingSeparator();
        x.setGroupingSeparator(a);
        char q = x.getGroupingSeparator();
        x.setGroupingSeparator(b);
        char r = x.getGroupingSeparator();
        x.setGroupingSeparator(q);
        char s = x.getGroupingSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetDecimalSeparator(DecimalFormatSymbols x, char a, char b) {
        char p = x.getDecimalSeparator();
        x.setDecimalSeparator(a);
        char q = x.getDecimalSeparator();
        x.setDecimalSeparator(b);
        char r = x.getDecimalSeparator();
        x.setDecimalSeparator(q);
        char s = x.getDecimalSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPerMill(DecimalFormatSymbols x, char a, char b) {
        char p = x.getPerMill();
        x.setPerMill(a);
        char q = x.getPerMill();
        x.setPerMill(b);
        char r = x.getPerMill();
        x.setPerMill(q);
        char s = x.getPerMill();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPercent(DecimalFormatSymbols x, char a, char b) {
        char p = x.getPercent();
        x.setPercent(a);
        char q = x.getPercent();
        x.setPercent(b);
        char r = x.getPercent();
        x.setPercent(q);
        char s = x.getPercent();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetDigit(DecimalFormatSymbols x, char a, char b) {
        char p = x.getDigit();
        x.setDigit(a);
        char q = x.getDigit();
        x.setDigit(b);
        char r = x.getDigit();
        x.setDigit(q);
        char s = x.getDigit();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPatternSeparator(DecimalFormatSymbols x, char a, char b) {
        char p = x.getPatternSeparator();
        x.setPatternSeparator(a);
        char q = x.getPatternSeparator();
        x.setPatternSeparator(b);
        char r = x.getPatternSeparator();
        x.setPatternSeparator(q);
        char s = x.getPatternSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMinusSign(DecimalFormatSymbols x, char a, char b) {
        char p = x.getMinusSign();
        x.setMinusSign(a);
        char q = x.getMinusSign();
        x.setMinusSign(b);
        char r = x.getMinusSign();
        x.setMinusSign(q);
        char s = x.getMinusSign();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMonetaryDecimalSeparator(DecimalFormatSymbols x, char a, char b) {
        char p = x.getMonetaryDecimalSeparator();
        x.setMonetaryDecimalSeparator(a);
        char q = x.getMonetaryDecimalSeparator();
        x.setMonetaryDecimalSeparator(b);
        char r = x.getMonetaryDecimalSeparator();
        x.setMonetaryDecimalSeparator(q);
        char s = x.getMonetaryDecimalSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMonetaryGroupingSeparator(DecimalFormatSymbols x, char a, char b) {
        char p = x.getMonetaryGroupingSeparator();
        x.setMonetaryGroupingSeparator(a);
        char q = x.getMonetaryGroupingSeparator();
        x.setMonetaryGroupingSeparator(b);
        char r = x.getMonetaryGroupingSeparator();
        x.setMonetaryGroupingSeparator(q);
        char s = x.getMonetaryGroupingSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetInfinity(DecimalFormatSymbols x, String a, String b) {
        String p = x.getInfinity();
        x.setInfinity(a);
        String q = x.getInfinity();
        x.setInfinity(b);
        String r = x.getInfinity();
        x.setInfinity(q);
        String s = x.getInfinity();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetNaN(DecimalFormatSymbols x, String a, String b) {
        String p = x.getNaN();
        x.setNaN(a);
        String q = x.getNaN();
        x.setNaN(b);
        String r = x.getNaN();
        x.setNaN(q);
        String s = x.getNaN();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetExponentSeparator(DecimalFormatSymbols x, String a, String b) {
        String p = x.getExponentSeparator();
        x.setExponentSeparator(a);
        String q = x.getExponentSeparator();
        x.setExponentSeparator(b);
        String r = x.getExponentSeparator();
        x.setExponentSeparator(q);
        String s = x.getExponentSeparator();
        //@ check q == a & r == b & s == a;
    }

    public static void sameHash(DecimalFormatSymbols x) {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
