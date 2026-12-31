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
        subclass();
        wrong_subclass_1();
        wrong_subclass_2();
        field("x");
        wrong_field("x");
        styles();
        wrong_styles_1();
        wrong_styles_2();
        forLocale();
        wrong_forLocale_1();
        wrong_forLocale_2();
        wrong_forLocale_3();
        parsing(NumberFormat.getNumberInstance(java.util.Locale.US), "x");
        wrong_parsing(NumberFormat.getNumberInstance(java.util.Locale.US), "x");
        resolveField(new OwnField());
        getSetMaximumIntegerDigits(NumberFormat.getInstance(), 3, 4);
        getSetMinimumIntegerDigits(NumberFormat.getInstance(), 3, 4);
        getSetMaximumFractionDigits(NumberFormat.getInstance(), 3, 4);
        getSetMinimumFractionDigits(NumberFormat.getInstance(), 3, 4);
        getSetGroupingUsed(NumberFormat.getInstance(), true, false);
        getSetParseIntegerOnly(NumberFormat.getInstance(), true, false);
        sameHash(NumberFormat.getInstance());
        System.out.println("DONE");
    }

    static class OwnField extends NumberFormat.Field {
        public OwnField() { super("x"); }
        public boolean resolve() {
            try { Object o = readResolve(); } catch (java.io.InvalidObjectException e) { return true; }
            return false;
        }
    }

    static class MyFormat extends NumberFormat {
        //@ public normal_behavior
        //@   ensures getMaximumIntegerDigits() == 40 & getMaximumFractionDigits() == 3 & !isParseIntegerOnly();
        //@ pure
        public MyFormat() { }
        public StringBuffer format(double number, StringBuffer toAppendTo, FieldPosition pos) { return toAppendTo; }
        public StringBuffer format(long number, StringBuffer toAppendTo, FieldPosition pos) { return toAppendTo; }
        public /*@ nullable */ Number parse(String source, ParsePosition parsePosition) { return null; }
    }

    static class MyField extends NumberFormat.Field {
        //@ public normal_behavior
        //-RAC@   ensures this.name == name;
        //@ pure
        public MyField(String name) { super(name); }

        //@ public normal_behavior
        //-RAC@   ensures \result == name;
        //@ spec_pure
        public String theName() { return getName(); }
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

    public static void subclass() throws ParseException {
        NumberFormat f = new MyFormat();
        int n = f.getMaximumIntegerDigits();
        //@ check n == 40;
        boolean b = f.isParseIntegerOnly();
        //@ check !b;
    }

    public static void field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n == s;
    }

    public static void styles() throws ParseException {
        NumberFormat.Style[] s = NumberFormat.Style.values();
        //@ check s.length == 2;
        NumberFormat.Style t = NumberFormat.Style.valueOf("LONG");
        //@ check t != null;
    }

    public static void forLocale() throws ParseException {
        NumberFormat a = NumberFormat.getNumberInstance(java.util.Locale.US), b = NumberFormat.getPercentInstance(java.util.Locale.US), c = NumberFormat.getCurrencyInstance(java.util.Locale.US);
        //@ check a != b;
        //@ check b != c;
        Object d = a.clone();
        //@ check d != a;
        c.setCurrency(java.util.Currency.getInstance("EUR"));
    }

    public static void parsing(NumberFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = f.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_subclass_1() throws ParseException {
        NumberFormat f = new MyFormat();
        int n = f.getMaximumIntegerDigits();
        //@ check n != 40;
    }

    public static void wrong_subclass_2() throws ParseException {
        NumberFormat f = new MyFormat();
        int n = f.getMaximumIntegerDigits();
        boolean b = f.isParseIntegerOnly();
        //@ check b;
    }

    public static void wrong_field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n != s;
    }

    public static void wrong_styles_1() throws ParseException {
        NumberFormat.Style[] s = NumberFormat.Style.values();
        //@ check s.length != 2;
    }

    public static void wrong_styles_2() throws ParseException {
        NumberFormat.Style[] s = NumberFormat.Style.values();
        NumberFormat.Style t = NumberFormat.Style.valueOf("LONG");
        //@ check t == null;
    }

    public static void wrong_forLocale_1() throws ParseException {
        NumberFormat a = NumberFormat.getNumberInstance(java.util.Locale.US), b = NumberFormat.getPercentInstance(java.util.Locale.US), c = NumberFormat.getCurrencyInstance(java.util.Locale.US);
        //@ check a == b;
    }

    public static void wrong_forLocale_2() throws ParseException {
        NumberFormat a = NumberFormat.getNumberInstance(java.util.Locale.US), b = NumberFormat.getPercentInstance(java.util.Locale.US), c = NumberFormat.getCurrencyInstance(java.util.Locale.US);
        //@ check b == c;
    }

    public static void wrong_forLocale_3() throws ParseException {
        NumberFormat a = NumberFormat.getNumberInstance(java.util.Locale.US), b = NumberFormat.getPercentInstance(java.util.Locale.US), c = NumberFormat.getCurrencyInstance(java.util.Locale.US);
        Object d = a.clone();
        //@ check d == a;
    }

    public static void wrong_parsing(NumberFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = f.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void resolveField(OwnField f) throws ParseException {
        boolean b = f.resolve();
    }

    public static void getSetMaximumIntegerDigits(NumberFormat x, int a, int b) throws ParseException {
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

    public static void getSetMinimumIntegerDigits(NumberFormat x, int a, int b) throws ParseException {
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

    public static void getSetMaximumFractionDigits(NumberFormat x, int a, int b) throws ParseException {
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

    public static void getSetMinimumFractionDigits(NumberFormat x, int a, int b) throws ParseException {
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

    public static void getSetGroupingUsed(NumberFormat x, boolean a, boolean b) throws ParseException {
        boolean p = x.isGroupingUsed();
        x.setGroupingUsed(a);
        boolean q = x.isGroupingUsed();
        x.setGroupingUsed(b);
        boolean r = x.isGroupingUsed();
        x.setGroupingUsed(q);
        boolean s = x.isGroupingUsed();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetParseIntegerOnly(NumberFormat x, boolean a, boolean b) throws ParseException {
        boolean p = x.isParseIntegerOnly();
        x.setParseIntegerOnly(a);
        boolean q = x.isParseIntegerOnly();
        x.setParseIntegerOnly(b);
        boolean r = x.isParseIntegerOnly();
        x.setParseIntegerOnly(q);
        boolean s = x.isParseIntegerOnly();
        //@ check q == a & r == b & s == a;
    }

    public static void sameHash(NumberFormat x) throws ParseException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
