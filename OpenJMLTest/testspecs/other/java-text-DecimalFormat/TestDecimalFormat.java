import java.text.*;
import java.math.RoundingMode;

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
}
