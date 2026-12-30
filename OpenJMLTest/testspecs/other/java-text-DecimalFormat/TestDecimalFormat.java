import java.text.*;
import java.math.RoundingMode;
import java.util.*;

public class TestDecimalFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        affixes(new DecimalFormat("0.0"), "abc");
        wrong_affixes_1(new DecimalFormat("0.0"), "abc");
        wrong_affixes_2(new DecimalFormat("0.0"), "abc");
        wrong_affixes_3(new DecimalFormat("0.0"), "abc");
        wrong_affixes_4(new DecimalFormat("0.0"), "abc");
        sizes(new DecimalFormat());
        wrong_sizes_1(new DecimalFormat());
        wrong_sizes_2(new DecimalFormat());
        wrong_sizes_3(new DecimalFormat());
        wrong_sizes_4(new DecimalFormat());
        wrong_sizes_5(new DecimalFormat());
        wrong_sizes_6(new DecimalFormat());
        badSize(new DecimalFormat());
        wrong_badSize(new DecimalFormat());
        use(new DecimalFormat("0.0"));
        wrong_use_1(new DecimalFormat("0.0"));
        wrong_use_2(new DecimalFormat("0.0"));
        wrong_use_3(new DecimalFormat("0.0"));
        wrong_use_4(new DecimalFormat("0.0"));
        equality(new DecimalFormat());
        wrong_equality_1(new DecimalFormat());
        wrong_equality_2(new DecimalFormat());
        withSymbols();
        wrong_withSymbols_1();
        wrong_withSymbols_2();
        wrong_withSymbols_3();
        parsing(new DecimalFormat("#0.00"), "x");
        wrong_parsing(new DecimalFormat("#0.00"), "x");
        getSetSymbols(new DecimalFormat("0"), new DecimalFormatSymbols(Locale.US));
        wrong_symbolsAreCopied(new DecimalFormat("0"), new DecimalFormatSymbols(Locale.US));
        getSetRounding(new DecimalFormat("0"));
        getSetFlags(new DecimalFormat("0"), true, 5);
        getSetPositivePrefix(new DecimalFormat("0"), "a", "b");
        getSetNegativePrefix(new DecimalFormat("0"), "a", "b");
        getSetPositiveSuffix(new DecimalFormat("0"), "a", "b");
        getSetNegativeSuffix(new DecimalFormat("0"), "a", "b");
        getSetMultiplier(new DecimalFormat("0"), 2, 3);
        getSetGroupingSize(new DecimalFormat("0"), 1, 2);
        getSetDecimalSeparatorAlwaysShown(new DecimalFormat("0"), true, false);
        getSetParseBigDecimal(new DecimalFormat("0"), true, false);
        getSetMaximumIntegerDigits(new DecimalFormat("0"), 3, 4);
        getSetMinimumIntegerDigits(new DecimalFormat("0"), 3, 4);
        getSetMaximumFractionDigits(new DecimalFormat("0"), 3, 4);
        getSetMinimumFractionDigits(new DecimalFormat("0"), 3, 4);
        getSetCurrency(new DecimalFormat("0"), java.util.Currency.getInstance("USD"), java.util.Currency.getInstance("EUR"));
        overrides(new DecimalFormat("0.0", new DecimalFormatSymbols(java.util.Locale.ROOT)));
        getSetGrouping(new DecimalFormat("0.0", new DecimalFormatSymbols(java.util.Locale.ROOT)));
        formats(new DecimalFormat("0.0", new DecimalFormatSymbols(java.util.Locale.ROOT)), new StringBuffer());
        System.out.println("DONE");
    }

    public static void affixes(DecimalFormat d, String s) throws ParseException {
        d.setPositivePrefix(s);
        //@ check d.getPositivePrefix() == s;
        d.setNegativePrefix(s);
        //@ check d.getNegativePrefix() == s;
        d.setPositiveSuffix(s);
        //@ check d.getPositiveSuffix() == s;
        d.setNegativeSuffix(s);
        //@ check d.getNegativeSuffix() == s;
    }

    public static void sizes(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        //@ check d.getMultiplier() == 100;
        d.setGroupingSize(4);
        //@ check d.getGroupingSize() == 4;
        d.setParseBigDecimal(true);
        //@ check d.isParseBigDecimal();
        d.setDecimalSeparatorAlwaysShown(true);
        //@ check d.isDecimalSeparatorAlwaysShown();
        d.setMaximumFractionDigits(5);
        //@ check d.getMaximumFractionDigits() == 5;
        d.setRoundingMode(RoundingMode.FLOOR);
        //@ check d.getRoundingMode() == RoundingMode.FLOOR;
    }

    public static void badSize(DecimalFormat d) throws ParseException {
        boolean thrown = false;
        try { d.setGroupingSize(128); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void use(DecimalFormat d) throws ParseException {
        StringBuffer b = new StringBuffer(), c = d.format(5L, b, new FieldPosition(0));
        //@ check c == b;
        Number n = d.parse("5");
        //@ check n != null;
        d.applyPattern("0.00");
        String p = d.toPattern(), q = d.toLocalizedPattern();
        //@ check p != null & q != null;
        DecimalFormatSymbols s = d.getDecimalFormatSymbols();
        d.setDecimalFormatSymbols(s);
        //@ check s != null;
    }

    public static void equality(DecimalFormat d) throws ParseException {
        boolean b = d.equals(d);
        //@ check b;
        boolean c = d.equals(null);
        //@ check !c;
    }

    public static void wrong_affixes_1(DecimalFormat d, String s) throws ParseException {
        d.setPositivePrefix(s);
        //@ check d.getPositivePrefix() != s;
    }

    public static void wrong_affixes_2(DecimalFormat d, String s) throws ParseException {
        d.setPositivePrefix(s);
        d.setNegativePrefix(s);
        //@ check d.getNegativePrefix() != s;
    }

    public static void wrong_affixes_3(DecimalFormat d, String s) throws ParseException {
        d.setPositivePrefix(s);
        d.setNegativePrefix(s);
        d.setPositiveSuffix(s);
        //@ check d.getPositiveSuffix() != s;
    }

    public static void wrong_affixes_4(DecimalFormat d, String s) throws ParseException {
        d.setPositivePrefix(s);
        d.setNegativePrefix(s);
        d.setPositiveSuffix(s);
        d.setNegativeSuffix(s);
        //@ check d.getNegativeSuffix() != s;
    }

    public static void wrong_sizes_1(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        //@ check d.getMultiplier() != 100;
    }

    public static void wrong_sizes_2(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        d.setGroupingSize(4);
        //@ check d.getGroupingSize() != 4;
    }

    public static void wrong_sizes_3(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        d.setGroupingSize(4);
        d.setParseBigDecimal(true);
        //@ check !d.isParseBigDecimal();
    }

    public static void wrong_sizes_4(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        d.setGroupingSize(4);
        d.setParseBigDecimal(true);
        d.setDecimalSeparatorAlwaysShown(true);
        //@ check !d.isDecimalSeparatorAlwaysShown();
    }

    public static void wrong_sizes_5(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        d.setGroupingSize(4);
        d.setParseBigDecimal(true);
        d.setDecimalSeparatorAlwaysShown(true);
        d.setMaximumFractionDigits(5);
        //@ check d.getMaximumFractionDigits() != 5;
    }

    public static void wrong_sizes_6(DecimalFormat d) throws ParseException {
        d.setMultiplier(100);
        d.setGroupingSize(4);
        d.setParseBigDecimal(true);
        d.setDecimalSeparatorAlwaysShown(true);
        d.setMaximumFractionDigits(5);
        d.setRoundingMode(RoundingMode.FLOOR);
        //@ check d.getRoundingMode() != RoundingMode.FLOOR;
    }

    public static void wrong_badSize(DecimalFormat d) throws ParseException {
        boolean thrown = false;
        try { d.setGroupingSize(128); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_use_1(DecimalFormat d) throws ParseException {
        StringBuffer b = new StringBuffer(), c = d.format(5L, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_use_2(DecimalFormat d) throws ParseException {
        StringBuffer b = new StringBuffer(), c = d.format(5L, b, new FieldPosition(0));
        Number n = d.parse("5");
        //@ check n == null;
    }

    public static void wrong_use_3(DecimalFormat d) throws ParseException {
        StringBuffer b = new StringBuffer(), c = d.format(5L, b, new FieldPosition(0));
        Number n = d.parse("5");
        d.applyPattern("0.00");
        String p = d.toPattern(), q = d.toLocalizedPattern();
        //@ check !(p != null & q != null);
    }

    public static void wrong_use_4(DecimalFormat d) throws ParseException {
        StringBuffer b = new StringBuffer(), c = d.format(5L, b, new FieldPosition(0));
        Number n = d.parse("5");
        d.applyPattern("0.00");
        String p = d.toPattern(), q = d.toLocalizedPattern();
        DecimalFormatSymbols s = d.getDecimalFormatSymbols();
        d.setDecimalFormatSymbols(s);
        //@ check s == null;
    }

    public static void wrong_equality_1(DecimalFormat d) throws ParseException {
        boolean b = d.equals(d);
        //@ check !b;
    }

    public static void wrong_equality_2(DecimalFormat d) throws ParseException {
        boolean b = d.equals(d);
        boolean c = d.equals(null);
        //@ check c;
    }

    public static void withSymbols() throws ParseException {
        DecimalFormat f = new DecimalFormat("#0.00", DecimalFormatSymbols.getInstance(java.util.Locale.US));
        f.applyLocalizedPattern("#0.0");
        f.setCurrency(java.util.Currency.getInstance("EUR"));
        /*@ nullable */ java.util.Currency c = f.getCurrency();
        f.setMinimumIntegerDigits(3);
        int n = f.getMinimumIntegerDigits();
        //@ check n == 3;
        n = f.getMaximumIntegerDigits();
        //@ check n >= 3;
        f.setMinimumFractionDigits(2);
        n = f.getMinimumFractionDigits();
        //@ check n == 2;
    }

    public static void parsing(DecimalFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Number o = f.parse(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_withSymbols_1() throws ParseException {
        DecimalFormat f = new DecimalFormat("#0.00", DecimalFormatSymbols.getInstance(java.util.Locale.US));
        f.applyLocalizedPattern("#0.0");
        f.setCurrency(java.util.Currency.getInstance("EUR"));
        /*@ nullable */ java.util.Currency c = f.getCurrency();
        f.setMinimumIntegerDigits(3);
        int n = f.getMinimumIntegerDigits();
        //@ check n != 3;
    }

    public static void wrong_withSymbols_2() throws ParseException {
        DecimalFormat f = new DecimalFormat("#0.00", DecimalFormatSymbols.getInstance(java.util.Locale.US));
        f.applyLocalizedPattern("#0.0");
        f.setCurrency(java.util.Currency.getInstance("EUR"));
        /*@ nullable */ java.util.Currency c = f.getCurrency();
        f.setMinimumIntegerDigits(3);
        int n = f.getMinimumIntegerDigits();
        n = f.getMaximumIntegerDigits();
        //@ check !(n >= 3);
    }

    public static void wrong_withSymbols_3() throws ParseException {
        DecimalFormat f = new DecimalFormat("#0.00", DecimalFormatSymbols.getInstance(java.util.Locale.US));
        f.applyLocalizedPattern("#0.0");
        f.setCurrency(java.util.Currency.getInstance("EUR"));
        /*@ nullable */ java.util.Currency c = f.getCurrency();
        f.setMinimumIntegerDigits(3);
        int n = f.getMinimumIntegerDigits();
        n = f.getMaximumIntegerDigits();
        f.setMinimumFractionDigits(2);
        n = f.getMinimumFractionDigits();
        //@ check n != 2;
    }

    public static void wrong_parsing(DecimalFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Number o = f.parse(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void getSetSymbols(DecimalFormat f, DecimalFormatSymbols s) throws ParseException {
        s.setZeroDigit('a');
        f.setDecimalFormatSymbols(s);
        s.setZeroDigit('b'); // f has a copy
        DecimalFormatSymbols t = f.getDecimalFormatSymbols();
        char c = t.getZeroDigit();
        //@ check c == 'a';
        t.setZeroDigit('d'); // also a copy
        char e = f.getDecimalFormatSymbols().getZeroDigit();
        //@ check e == 'a';
    }

    public static void wrong_symbolsAreCopied(DecimalFormat f, DecimalFormatSymbols s) throws ParseException {
        f.setDecimalFormatSymbols(s);
        s.setZeroDigit('b');
        char c = f.getDecimalFormatSymbols().getZeroDigit();
        //@ check c == 'b';
    }

    public static void getSetRounding(DecimalFormat f) throws ParseException {
        f.setRoundingMode(java.math.RoundingMode.UP);
        java.math.RoundingMode a = f.getRoundingMode();
        f.setRoundingMode(java.math.RoundingMode.DOWN);
        java.math.RoundingMode b = f.getRoundingMode();
        //@ check a == java.math.RoundingMode.UP & b == java.math.RoundingMode.DOWN;
    }

    public static void getSetFlags(DecimalFormat f, boolean b, int n) throws ParseException {
        f.setDecimalSeparatorAlwaysShown(b);
        boolean x = f.isDecimalSeparatorAlwaysShown();
        f.setDecimalSeparatorAlwaysShown(!b);
        boolean y = f.isDecimalSeparatorAlwaysShown();
        f.setParseBigDecimal(b);
        boolean z = f.isParseBigDecimal();
        f.setMultiplier(n);
        int m = f.getMultiplier();
        //@ check x == b & y == !b & z == b & m == n;
    }

    public static void getSetPositivePrefix(DecimalFormat x, String a, String b) throws ParseException {
        String p = x.getPositivePrefix();
        x.setPositivePrefix(a);
        String q = x.getPositivePrefix();
        x.setPositivePrefix(b);
        String r = x.getPositivePrefix();
        x.setPositivePrefix(q);
        String s = x.getPositivePrefix();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetNegativePrefix(DecimalFormat x, String a, String b) throws ParseException {
        String p = x.getNegativePrefix();
        x.setNegativePrefix(a);
        String q = x.getNegativePrefix();
        x.setNegativePrefix(b);
        String r = x.getNegativePrefix();
        x.setNegativePrefix(q);
        String s = x.getNegativePrefix();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetPositiveSuffix(DecimalFormat x, String a, String b) throws ParseException {
        String p = x.getPositiveSuffix();
        x.setPositiveSuffix(a);
        String q = x.getPositiveSuffix();
        x.setPositiveSuffix(b);
        String r = x.getPositiveSuffix();
        x.setPositiveSuffix(q);
        String s = x.getPositiveSuffix();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetNegativeSuffix(DecimalFormat x, String a, String b) throws ParseException {
        String p = x.getNegativeSuffix();
        x.setNegativeSuffix(a);
        String q = x.getNegativeSuffix();
        x.setNegativeSuffix(b);
        String r = x.getNegativeSuffix();
        x.setNegativeSuffix(q);
        String s = x.getNegativeSuffix();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMultiplier(DecimalFormat x, int a, int b) throws ParseException {
        int p = x.getMultiplier();
        x.setMultiplier(a);
        int q = x.getMultiplier();
        x.setMultiplier(b);
        int r = x.getMultiplier();
        x.setMultiplier(q);
        int s = x.getMultiplier();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetGroupingSize(DecimalFormat x, int a, int b) throws ParseException {
        if (a < 0 || b < 0 || a > 127 || b > 127) return;
        int p = x.getGroupingSize();
        x.setGroupingSize(a);
        int q = x.getGroupingSize();
        x.setGroupingSize(b);
        int r = x.getGroupingSize();
        x.setGroupingSize(q);
        int s = x.getGroupingSize();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetDecimalSeparatorAlwaysShown(DecimalFormat x, boolean a, boolean b) throws ParseException {
        boolean p = x.isDecimalSeparatorAlwaysShown();
        x.setDecimalSeparatorAlwaysShown(a);
        boolean q = x.isDecimalSeparatorAlwaysShown();
        x.setDecimalSeparatorAlwaysShown(b);
        boolean r = x.isDecimalSeparatorAlwaysShown();
        x.setDecimalSeparatorAlwaysShown(q);
        boolean s = x.isDecimalSeparatorAlwaysShown();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetParseBigDecimal(DecimalFormat x, boolean a, boolean b) throws ParseException {
        boolean p = x.isParseBigDecimal();
        x.setParseBigDecimal(a);
        boolean q = x.isParseBigDecimal();
        x.setParseBigDecimal(b);
        boolean r = x.isParseBigDecimal();
        x.setParseBigDecimal(q);
        boolean s = x.isParseBigDecimal();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMaximumIntegerDigits(DecimalFormat x, int a, int b) throws ParseException {
        if (a < 0 || b < 0 || a > 300 || b > 300) return;
        int p = x.getMaximumIntegerDigits();
        x.setMaximumIntegerDigits(a);
        int q = x.getMaximumIntegerDigits();
        x.setMaximumIntegerDigits(b);
        int r = x.getMaximumIntegerDigits();
        x.setMaximumIntegerDigits(q);
        int s = x.getMaximumIntegerDigits();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMinimumIntegerDigits(DecimalFormat x, int a, int b) throws ParseException {
        if (a < 0 || b < 0 || a > 300 || b > 300) return;
        int p = x.getMinimumIntegerDigits();
        x.setMinimumIntegerDigits(a);
        int q = x.getMinimumIntegerDigits();
        x.setMinimumIntegerDigits(b);
        int r = x.getMinimumIntegerDigits();
        x.setMinimumIntegerDigits(q);
        int s = x.getMinimumIntegerDigits();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMaximumFractionDigits(DecimalFormat x, int a, int b) throws ParseException {
        if (a < 0 || b < 0 || a > 300 || b > 300) return;
        int p = x.getMaximumFractionDigits();
        x.setMaximumFractionDigits(a);
        int q = x.getMaximumFractionDigits();
        x.setMaximumFractionDigits(b);
        int r = x.getMaximumFractionDigits();
        x.setMaximumFractionDigits(q);
        int s = x.getMaximumFractionDigits();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetMinimumFractionDigits(DecimalFormat x, int a, int b) throws ParseException {
        if (a < 0 || b < 0 || a > 300 || b > 300) return;
        int p = x.getMinimumFractionDigits();
        x.setMinimumFractionDigits(a);
        int q = x.getMinimumFractionDigits();
        x.setMinimumFractionDigits(b);
        int r = x.getMinimumFractionDigits();
        x.setMinimumFractionDigits(q);
        int s = x.getMinimumFractionDigits();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetCurrency(DecimalFormat f, java.util.Currency a, java.util.Currency b) throws ParseException {
        f.setCurrency(a);
        /*@ nullable */ java.util.Currency p = f.getCurrency();
        f.setCurrency(b);
        /*@ nullable */ java.util.Currency q = f.getCurrency();
        //@ check p == a & q == b;
    }

    public static void overrides(DecimalFormat f) throws ParseException {
        Object c = f.clone();
        int h = f.hashCode();
        int k = f.hashCode();
        //@ check c != f & h == k;
    }

    public static void getSetGrouping(DecimalFormat f) throws ParseException {
        f.setGroupingUsed(true);
        boolean a = f.isGroupingUsed();
        f.setGroupingUsed(false);
        boolean b = f.isGroupingUsed();
        //@ check a & !b;
    }

    public static void formats(DecimalFormat f, StringBuffer b) throws ParseException {
        StringBuffer r = f.format(5.0, b, new FieldPosition(0));
        StringBuffer s = f.format(Integer.valueOf(5), b, new FieldPosition(0));
        AttributedCharacterIterator i = f.formatToCharacterIterator(Integer.valueOf(5));
        //@ check r == b & s == b & i != null;
    }
}
