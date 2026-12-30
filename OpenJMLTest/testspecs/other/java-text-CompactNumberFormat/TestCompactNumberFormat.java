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
}
