import java.text.*;
import java.math.RoundingMode;

public class TestCompactNumberFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        settings(make());
        wrong_settings_1(make());
        wrong_settings_2(make());
        wrong_settings_3(make());
        wrong_settings_4(make());
        badSize(make());
        wrong_badSize(make());
        construct();
        wrong_construct_1();
        wrong_construct_2();
        integerOnly(new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}));
        wrong_integerOnly_1(new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}));
        wrong_integerOnly_2(new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}));
        parsing(new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}), "x");
        wrong_parsing(new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}), "x");
        getSetRoundingMode((CompactNumberFormat)NumberFormat.getCompactNumberInstance(), java.math.RoundingMode.UP, java.math.RoundingMode.DOWN);
        getSetParseBigDecimal((CompactNumberFormat)NumberFormat.getCompactNumberInstance(), true, false);
        getSetGroupingUsed((CompactNumberFormat)NumberFormat.getCompactNumberInstance(), true, false);
        getSetParseIntegerOnly((CompactNumberFormat)NumberFormat.getCompactNumberInstance(), true, false);
        getSetGroupingSize((CompactNumberFormat)NumberFormat.getCompactNumberInstance(), 1, 2);
        getSetDigits(make());
        overrides(make());
        formats(make(), new StringBuffer());
        formatObject(make(), new StringBuffer());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static CompactNumberFormat make() {
        return (CompactNumberFormat)NumberFormat.getCompactNumberInstance(java.util.Locale.US, NumberFormat.Style.SHORT);
    }

    public static void settings(CompactNumberFormat f) {
        f.setGroupingSize(3);
        int n = f.getGroupingSize();
        //@ check n == 3;
        f.setParseBigDecimal(true);
        boolean b = f.isParseBigDecimal();
        //@ check b;
        f.setRoundingMode(RoundingMode.UP);
        RoundingMode m = f.getRoundingMode();
        //@ check m == RoundingMode.UP;
        f.setGroupingUsed(true);
        b = f.isGroupingUsed();
        //@ check b;
    }

    public static void badSize(CompactNumberFormat f) {
        boolean thrown = false;
        try { f.setGroupingSize(128); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_settings_1(CompactNumberFormat f) {
        f.setGroupingSize(3);
        int n = f.getGroupingSize();
        //@ check n != 3;
    }

    public static void wrong_settings_2(CompactNumberFormat f) {
        f.setGroupingSize(3);
        int n = f.getGroupingSize();
        f.setParseBigDecimal(true);
        boolean b = f.isParseBigDecimal();
        //@ check !b;
    }

    public static void wrong_settings_3(CompactNumberFormat f) {
        f.setGroupingSize(3);
        int n = f.getGroupingSize();
        f.setParseBigDecimal(true);
        boolean b = f.isParseBigDecimal();
        f.setRoundingMode(RoundingMode.UP);
        RoundingMode m = f.getRoundingMode();
        //@ check m != RoundingMode.UP;
    }

    public static void wrong_settings_4(CompactNumberFormat f) {
        f.setGroupingSize(3);
        int n = f.getGroupingSize();
        f.setParseBigDecimal(true);
        boolean b = f.isParseBigDecimal();
        f.setRoundingMode(RoundingMode.UP);
        RoundingMode m = f.getRoundingMode();
        f.setGroupingUsed(true);
        b = f.isGroupingUsed();
        //@ check !b;
    }

    public static void wrong_badSize(CompactNumberFormat f) {
        boolean thrown = false;
        try { f.setGroupingSize(128); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void construct() {
        CompactNumberFormat f = new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"});
        java.math.RoundingMode m = f.getRoundingMode();
        //@ check m == java.math.RoundingMode.HALF_EVEN;
        f = new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}, "");
        m = f.getRoundingMode();
        //@ check m == java.math.RoundingMode.HALF_EVEN;
    }

    public static void integerOnly(CompactNumberFormat f) {
        f.setParseIntegerOnly(true);
        boolean b = f.isParseIntegerOnly();
        //@ check b;
        CompactNumberFormat g = f.clone();
        //@ check g != f;
    }

    public static void parsing(CompactNumberFormat f, String s) {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Number o = f.parse(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_construct_1() {
        CompactNumberFormat f = new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"});
        java.math.RoundingMode m = f.getRoundingMode();
        //@ check m != java.math.RoundingMode.HALF_EVEN;
    }

    public static void wrong_construct_2() {
        CompactNumberFormat f = new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"});
        java.math.RoundingMode m = f.getRoundingMode();
        f = new CompactNumberFormat("#,##0.##", DecimalFormatSymbols.getInstance(java.util.Locale.US), new String[]{"", "0", "00", "0K"}, "");
        m = f.getRoundingMode();
        //@ check m != java.math.RoundingMode.HALF_EVEN;
    }

    public static void wrong_integerOnly_1(CompactNumberFormat f) {
        f.setParseIntegerOnly(true);
        boolean b = f.isParseIntegerOnly();
        //@ check !b;
    }

    public static void wrong_integerOnly_2(CompactNumberFormat f) {
        f.setParseIntegerOnly(true);
        boolean b = f.isParseIntegerOnly();
        CompactNumberFormat g = f.clone();
        //@ check g == f;
    }

    public static void wrong_parsing(CompactNumberFormat f, String s) {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Number o = f.parse(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void getSetRoundingMode(CompactNumberFormat x, java.math.RoundingMode a, java.math.RoundingMode b) {
        java.math.RoundingMode p = x.getRoundingMode();
        x.setRoundingMode(a);
        java.math.RoundingMode q = x.getRoundingMode();
        x.setRoundingMode(b);
        java.math.RoundingMode r = x.getRoundingMode();
        x.setRoundingMode(q);
        java.math.RoundingMode s = x.getRoundingMode();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetParseBigDecimal(CompactNumberFormat x, boolean a, boolean b) {
        boolean p = x.isParseBigDecimal();
        x.setParseBigDecimal(a);
        boolean q = x.isParseBigDecimal();
        x.setParseBigDecimal(b);
        boolean r = x.isParseBigDecimal();
        x.setParseBigDecimal(q);
        boolean s = x.isParseBigDecimal();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetGroupingUsed(CompactNumberFormat x, boolean a, boolean b) {
        boolean p = x.isGroupingUsed();
        x.setGroupingUsed(a);
        boolean q = x.isGroupingUsed();
        x.setGroupingUsed(b);
        boolean r = x.isGroupingUsed();
        x.setGroupingUsed(q);
        boolean s = x.isGroupingUsed();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetParseIntegerOnly(CompactNumberFormat x, boolean a, boolean b) {
        boolean p = x.isParseIntegerOnly();
        x.setParseIntegerOnly(a);
        boolean q = x.isParseIntegerOnly();
        x.setParseIntegerOnly(b);
        boolean r = x.isParseIntegerOnly();
        x.setParseIntegerOnly(q);
        boolean s = x.isParseIntegerOnly();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetGroupingSize(CompactNumberFormat x, int a, int b) {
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

    public static void getSetDigits(CompactNumberFormat f) {
        f.setMaximumIntegerDigits(9);
        f.setMinimumIntegerDigits(2);
        f.setMaximumFractionDigits(5);
        f.setMinimumFractionDigits(1);
        int a = f.getMaximumIntegerDigits(), b = f.getMinimumIntegerDigits(), c = f.getMaximumFractionDigits(), d = f.getMinimumFractionDigits();
        f.setMaximumIntegerDigits(8);
        f.setMinimumIntegerDigits(3);
        f.setMaximumFractionDigits(6);
        f.setMinimumFractionDigits(2);
        int a2 = f.getMaximumIntegerDigits(), b2 = f.getMinimumIntegerDigits(), c2 = f.getMaximumFractionDigits(), d2 = f.getMinimumFractionDigits();
        //@ check a == 9 & b == 2 & c == 5 & d == 1;
        //@ check a2 == 8 & b2 == 3 & c2 == 6 & d2 == 2;
    }

    public static void overrides(CompactNumberFormat f) {
        boolean e = f.equals(f);
        int h = f.hashCode();
        int k = f.hashCode();
        //@ check e & h == k;
    }

    public static void formats(CompactNumberFormat f, StringBuffer b) {
        StringBuffer r = f.format(5L, b, new FieldPosition(0));
        StringBuffer s = f.format(5.0, b, new FieldPosition(0));
        //@ check r == b & s == b;
    }

    public static void formatObject(CompactNumberFormat f, StringBuffer b) {
        StringBuffer r = f.format(Integer.valueOf(5), b, new FieldPosition(0));
        AttributedCharacterIterator i = f.formatToCharacterIterator(Integer.valueOf(5));
        //@ check r == b & i != null;
    }
}
