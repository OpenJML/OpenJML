import java.text.*;
import java.util.Locale;

public class TestNumberFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        maximumInteger(NumberFormat.getInstance(Locale.ROOT), -3);
        wrong_maximumInteger_1(NumberFormat.getInstance(Locale.ROOT), -3);
        wrong_maximumInteger_2(NumberFormat.getInstance(Locale.ROOT), -3);
        wrong_maximumInteger_3(NumberFormat.getInstance(Locale.ROOT), -3);
        minimumInteger(NumberFormat.getInstance(Locale.ROOT));
        wrong_minimumInteger_1(NumberFormat.getInstance(Locale.ROOT));
        wrong_minimumInteger_2(NumberFormat.getInstance(Locale.ROOT));
        maximumFraction(NumberFormat.getInstance(Locale.ROOT));
        wrong_maximumFraction_1(NumberFormat.getInstance(Locale.ROOT));
        wrong_maximumFraction_2(NumberFormat.getInstance(Locale.ROOT));
        minimumFraction(NumberFormat.getInstance(Locale.ROOT));
        wrong_minimumFraction_1(NumberFormat.getInstance(Locale.ROOT));
        wrong_minimumFraction_2(NumberFormat.getInstance(Locale.ROOT));
        flags(NumberFormat.getInstance(Locale.ROOT), true);
        wrong_flags_1(NumberFormat.getInstance(Locale.ROOT), true);
        wrong_flags_2(NumberFormat.getInstance(Locale.ROOT), true);
        format(NumberFormat.getInstance(Locale.ROOT));
        wrong_format_1(NumberFormat.getInstance(Locale.ROOT));
        wrong_format_2(NumberFormat.getInstance(Locale.ROOT));
        wrong_format_3(NumberFormat.getInstance(Locale.ROOT));
        wrong_format_4(NumberFormat.getInstance(Locale.ROOT));
        wrong_format_5(NumberFormat.getInstance(Locale.ROOT));
        parse(NumberFormat.getInstance(Locale.ROOT));
        wrong_parse(NumberFormat.getInstance(Locale.ROOT));
        instances();
        wrong_instances_1();
        wrong_instances_2();
        wrong_instances_3();
        equality(NumberFormat.getInstance(Locale.ROOT));
        wrong_equality_1(NumberFormat.getInstance(Locale.ROOT));
        wrong_equality_2(NumberFormat.getInstance(Locale.ROOT));
        modes(NumberFormat.getInstance(Locale.ROOT));
        wrong_modes(NumberFormat.getInstance(Locale.ROOT));
        System.out.println("DONE");
    }

    public static void maximumInteger(NumberFormat f, int n) throws ParseException {
        f.setMinimumFractionDigits(2);
        f.setMaximumIntegerDigits(n);
        //@ check f.getMaximumIntegerDigits() == (n < 0 ? 0 : n);
        //@ check f.getMinimumIntegerDigits() <= f.getMaximumIntegerDigits();
        //@ check f.getMinimumFractionDigits() == 2;
    }

    public static void minimumInteger(NumberFormat f) throws ParseException {
        f.setMaximumIntegerDigits(5);
        f.setMinimumIntegerDigits(8);
        //@ check f.getMinimumIntegerDigits() == 8;
        //@ check f.getMaximumIntegerDigits() == 8;
    }

    public static void maximumFraction(NumberFormat f) throws ParseException {
        f.setMinimumFractionDigits(1);
        f.setMaximumFractionDigits(4);
        //@ check f.getMaximumFractionDigits() == 4;
        //@ check f.getMinimumFractionDigits() == 1;
    }

    public static void minimumFraction(NumberFormat f) throws ParseException {
        f.setMaximumFractionDigits(4);
        f.setMinimumFractionDigits(6);
        //@ check f.getMaximumFractionDigits() == 6;
        //@ check f.getMinimumFractionDigits() == 6;
    }

    public static void flags(NumberFormat f, boolean b) throws ParseException {
        f.setGroupingUsed(b);
        //@ check f.isGroupingUsed() == b;
        f.setParseIntegerOnly(!b);
        //@ check f.isParseIntegerOnly() == !b;
    }

    public static void format(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        //@ check s != null;
        String t = f.format(3.5);
        //@ check t != null;
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(5L, b, new FieldPosition(0));
        //@ check c == b;
        c = f.format(5.5, b, new FieldPosition(0));
        //@ check c == b;
        c = f.format((Object)5, b, new FieldPosition(0));
        //@ check c == b;
    }

    public static void parse(NumberFormat f) throws ParseException {
        Number n = f.parse("12");
        //@ check n != null;
        /*@ nullable */ Number m = f.parse("x", new ParsePosition(0));
    }

    public static void instances() throws ParseException {
        NumberFormat f = NumberFormat.getInstance(), g = NumberFormat.getNumberInstance();
        //@ check f != g;
        f = NumberFormat.getIntegerInstance();
        f = NumberFormat.getCurrencyInstance();
        f = NumberFormat.getPercentInstance();
        f = NumberFormat.getCompactNumberInstance();
        f = NumberFormat.getIntegerInstance(Locale.ROOT);
        f = NumberFormat.getCompactNumberInstance(Locale.US, NumberFormat.Style.SHORT);
        //@ check f != g;
        Locale[] a = NumberFormat.getAvailableLocales();
        //@ check a != null;
    }

    public static void equality(NumberFormat f) throws ParseException {
        boolean b = f.equals(f);
        //@ check b;
        boolean c = f.equals(null);
        //@ check !c;
    }

    public static void modes(NumberFormat f) throws ParseException {
        f.setRoundingMode(java.math.RoundingMode.DOWN);
        java.math.RoundingMode r = f.getRoundingMode();
        //@ check r != null;
        /*@ nullable */ java.util.Currency c = f.getCurrency();
    }

    public static void wrong_maximumInteger_1(NumberFormat f, int n) throws ParseException {
        f.setMinimumFractionDigits(2);
        f.setMaximumIntegerDigits(n);
        //@ check !(f.getMaximumIntegerDigits() == (n < 0 ? 0 : n));
    }

    public static void wrong_maximumInteger_2(NumberFormat f, int n) throws ParseException {
        f.setMinimumFractionDigits(2);
        f.setMaximumIntegerDigits(n);
        //@ check !(f.getMinimumIntegerDigits() <= f.getMaximumIntegerDigits());
    }

    public static void wrong_maximumInteger_3(NumberFormat f, int n) throws ParseException {
        f.setMinimumFractionDigits(2);
        f.setMaximumIntegerDigits(n);
        //@ check f.getMinimumFractionDigits() != 2;
    }

    public static void wrong_minimumInteger_1(NumberFormat f) throws ParseException {
        f.setMaximumIntegerDigits(5);
        f.setMinimumIntegerDigits(8);
        //@ check f.getMinimumIntegerDigits() != 8;
    }

    public static void wrong_minimumInteger_2(NumberFormat f) throws ParseException {
        f.setMaximumIntegerDigits(5);
        f.setMinimumIntegerDigits(8);
        //@ check f.getMaximumIntegerDigits() != 8;
    }

    public static void wrong_maximumFraction_1(NumberFormat f) throws ParseException {
        f.setMinimumFractionDigits(1);
        f.setMaximumFractionDigits(4);
        //@ check f.getMaximumFractionDigits() != 4;
    }

    public static void wrong_maximumFraction_2(NumberFormat f) throws ParseException {
        f.setMinimumFractionDigits(1);
        f.setMaximumFractionDigits(4);
        //@ check f.getMinimumFractionDigits() != 1;
    }

    public static void wrong_minimumFraction_1(NumberFormat f) throws ParseException {
        f.setMaximumFractionDigits(4);
        f.setMinimumFractionDigits(6);
        //@ check f.getMaximumFractionDigits() != 6;
    }

    public static void wrong_minimumFraction_2(NumberFormat f) throws ParseException {
        f.setMaximumFractionDigits(4);
        f.setMinimumFractionDigits(6);
        //@ check f.getMinimumFractionDigits() != 6;
    }

    public static void wrong_flags_1(NumberFormat f, boolean b) throws ParseException {
        f.setGroupingUsed(b);
        //@ check f.isGroupingUsed() != b;
    }

    public static void wrong_flags_2(NumberFormat f, boolean b) throws ParseException {
        f.setGroupingUsed(b);
        f.setParseIntegerOnly(!b);
        //@ check !(f.isParseIntegerOnly() == !b);
    }

    public static void wrong_format_1(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        //@ check s == null;
    }

    public static void wrong_format_2(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        String t = f.format(3.5);
        //@ check t == null;
    }

    public static void wrong_format_3(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        String t = f.format(3.5);
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(5L, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_format_4(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        String t = f.format(3.5);
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(5L, b, new FieldPosition(0));
        c = f.format(5.5, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_format_5(NumberFormat f) throws ParseException {
        String s = f.format(3L);
        String t = f.format(3.5);
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(5L, b, new FieldPosition(0));
        c = f.format(5.5, b, new FieldPosition(0));
        c = f.format((Object)5, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_parse(NumberFormat f) throws ParseException {
        Number n = f.parse("12");
        //@ check n == null;
        /*@ nullable */ Number m = f.parse("x", new ParsePosition(0));
    }

    public static void wrong_instances_1() throws ParseException {
        NumberFormat f = NumberFormat.getInstance(), g = NumberFormat.getNumberInstance();
        //@ check f == g;
    }

    public static void wrong_instances_2() throws ParseException {
        NumberFormat f = NumberFormat.getInstance(), g = NumberFormat.getNumberInstance();
        f = NumberFormat.getIntegerInstance();
        f = NumberFormat.getCurrencyInstance();
        f = NumberFormat.getPercentInstance();
        f = NumberFormat.getCompactNumberInstance();
        f = NumberFormat.getIntegerInstance(Locale.ROOT);
        f = NumberFormat.getCompactNumberInstance(Locale.US, NumberFormat.Style.SHORT);
        //@ check f == g;
    }

    public static void wrong_instances_3() throws ParseException {
        NumberFormat f = NumberFormat.getInstance(), g = NumberFormat.getNumberInstance();
        f = NumberFormat.getIntegerInstance();
        f = NumberFormat.getCurrencyInstance();
        f = NumberFormat.getPercentInstance();
        f = NumberFormat.getCompactNumberInstance();
        f = NumberFormat.getIntegerInstance(Locale.ROOT);
        f = NumberFormat.getCompactNumberInstance(Locale.US, NumberFormat.Style.SHORT);
        Locale[] a = NumberFormat.getAvailableLocales();
        //@ check a == null;
    }

    public static void wrong_equality_1(NumberFormat f) throws ParseException {
        boolean b = f.equals(f);
        //@ check !b;
    }

    public static void wrong_equality_2(NumberFormat f) throws ParseException {
        boolean b = f.equals(f);
        boolean c = f.equals(null);
        //@ check c;
    }

    public static void wrong_modes(NumberFormat f) throws ParseException {
        f.setRoundingMode(java.math.RoundingMode.DOWN);
        java.math.RoundingMode r = f.getRoundingMode();
        //@ check r == null;
        /*@ nullable */ java.util.Currency c = f.getCurrency();
    }
}
