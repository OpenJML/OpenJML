import java.text.*;
import java.util.Locale;

public class TestMessageFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        locale(Locale.ROOT);
        wrong_locale_1(Locale.ROOT);
        wrong_locale_2(Locale.ROOT);
        format("x");
        wrong_format_1("x");
        wrong_format_2("x");
        formats(new MessageFormat("a {0}"), Locale.ROOT);
        wrong_formats_1(new MessageFormat("a {0}"), Locale.ROOT);
        parse(new MessageFormat("a {0}"));
        wrong_parse_1(new MessageFormat("a {0}"));
        wrong_parse_2(new MessageFormat("a {0}"));
        equality(new MessageFormat("a {0}"));
        wrong_equality_1(new MessageFormat("a {0}"));
        wrong_equality_2(new MessageFormat("a {0}"));
        wrong_equality_3(new MessageFormat("a {0}"));
        field("x");
        wrong_field("x");
        byArgument(new MessageFormat("a {0} b {1}"));
        wrong_byArgument(new MessageFormat("a {0} b {1}"));
        parsing(new MessageFormat("a {0} b {1}"), "x");
        wrong_parsing(new MessageFormat("a {0} b {1}"), "x");
        resolveField(new OwnField());
        getSetFormat(new MessageFormat("{0} {1}"), new DecimalFormat("0"), new DecimalFormat("00"));
        badIndex(new MessageFormat("{0}"), new DecimalFormat("0"), 1);
        wrong_formatsAreCopies(new MessageFormat("{0} {1}"), new DecimalFormat("0"));
        setAllFormats(new MessageFormat("{0} {1}"), new DecimalFormat("0"), new DecimalFormat("00"));
        byIndex(new MessageFormat("{0} {1}"), new DecimalFormat("0"));
        overrides(new MessageFormat("a {0}"), new StringBuffer());
        System.out.println("DONE");
    }

    static class OwnField extends MessageFormat.Field {
        public OwnField() { super("x"); }
        public boolean resolve() {
            try { Object o = readResolve(); } catch (java.io.InvalidObjectException e) { return true; }
            return false;
        }
    }

    static class MyField extends MessageFormat.Field {
        //@ public normal_behavior
        //-RAC@   ensures this.name == name;
        //@ pure
        public MyField(String name) { super(name); }

        //@ public normal_behavior
        //-RAC@   ensures \result == name;
        //@ spec_pure
        public String theName() { return getName(); }
    }

    public static void locale(Locale l) throws ParseException {
        MessageFormat m = new MessageFormat("a {0}", l);
        //@ check m.getLocale() == l;
        m.setLocale(null);
        //@ check m.getLocale() == null;
    }

    public static void format(Object o) throws ParseException {
        String s = MessageFormat.format("a {0}", o);
        //@ check s != null;
        MessageFormat m = new MessageFormat("a {0}");
        StringBuffer b = new StringBuffer();
        StringBuffer c = m.format(new Object[]{ o }, b, new FieldPosition(0));
        //@ check c == b;
    }

    public static void formats(MessageFormat m, Locale l) throws ParseException {
        m.setLocale(l);
        /*@ nullable */ Format[] f = m.getFormats();
        //@ check f != null;
        if (f.length == 0) return;
        m.setFormats(f);
        m.setFormatsByArgumentIndex(f);
        m.setFormatByArgumentIndex(5, null);
        m.setFormat(0, null);
        //@ check m.getLocale() == l;
        m.applyPattern("b {0}");
        //@ check m.getLocale() == l;
        String p = m.toPattern();
        //@ check p != null;
    }

    public static void parse(MessageFormat m) throws ParseException {
        /*@ nullable */ Object[] a = m.parse("a b");
        //@ check a != null;
        /*@ nullable */ Object /*@ nullable */ [] b = m.parse(null, new ParsePosition(0));
        //@ check b.length == 0;
    }

    public static void equality(MessageFormat m) throws ParseException {
        boolean b = m.equals(m);
        //@ check b;
        boolean c = m.equals(null);
        //@ check !c;
        Object k = m.clone();
        //@ check k != m;
    }

    public static void wrong_locale_1(Locale l) throws ParseException {
        MessageFormat m = new MessageFormat("a {0}", l);
        //@ check m.getLocale() != l;
    }

    public static void wrong_locale_2(Locale l) throws ParseException {
        MessageFormat m = new MessageFormat("a {0}", l);
        m.setLocale(null);
        //@ check m.getLocale() != null;
    }

    public static void wrong_format_1(Object o) throws ParseException {
        String s = MessageFormat.format("a {0}", o);
        //@ check s == null;
    }

    public static void wrong_format_2(Object o) throws ParseException {
        String s = MessageFormat.format("a {0}", o);
        MessageFormat m = new MessageFormat("a {0}");
        StringBuffer b = new StringBuffer();
        StringBuffer c = m.format(new Object[]{ o }, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_formats_1(MessageFormat m, Locale l) throws ParseException {
        m.setLocale(l);
        /*@ nullable */ Format[] f = m.getFormats();
        //@ check f == null;
    }

    public static void wrong_parse_1(MessageFormat m) throws ParseException {
        /*@ nullable */ Object[] a = m.parse("a b");
        //@ check a == null;
    }

    public static void wrong_parse_2(MessageFormat m) throws ParseException {
        /*@ nullable */ Object[] a = m.parse("a b");
        /*@ nullable */ Object /*@ nullable */ [] b = m.parse(null, new ParsePosition(0));
        //@ check b.length != 0;
    }

    public static void wrong_equality_1(MessageFormat m) throws ParseException {
        boolean b = m.equals(m);
        //@ check !b;
    }

    public static void wrong_equality_2(MessageFormat m) throws ParseException {
        boolean b = m.equals(m);
        boolean c = m.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3(MessageFormat m) throws ParseException {
        boolean b = m.equals(m);
        boolean c = m.equals(null);
        Object k = m.clone();
        //@ check k == m;
    }

    public static void field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n == s;
    }

    public static void byArgument(MessageFormat m) throws ParseException {
        /*@ nullable */ Format[] a = m.getFormatsByArgumentIndex(), b = m.getFormatsByArgumentIndex();
        //@ check a != b;
    }

    public static void parsing(MessageFormat m, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = m.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n != s;
    }

    public static void wrong_byArgument(MessageFormat m) throws ParseException {
        /*@ nullable */ Format[] a = m.getFormatsByArgumentIndex(), b = m.getFormatsByArgumentIndex();
        //@ check a == b;
    }

    public static void wrong_parsing(MessageFormat m, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = m.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void resolveField(OwnField f) throws ParseException {
        boolean b = f.resolve();
    }

    public static void getSetFormat(MessageFormat f, Format g, Format h) throws ParseException {
        if (f.getFormats().length != 2) return;
        f.setFormat(0, g);
        f.setFormat(1, h);
        /*@ nullable */ Format[] a = f.getFormats();
        //@ check a.length == 2;
        f.setFormat(0, null);
        /*@ nullable */ Format[] b = f.getFormats();
        //@ check b.length == 2;
        //@ check a[0] == g & a[1] == h;
        //@ check b[0] == null & b[1] == h;
    }

    public static void badIndex(MessageFormat f, Format g, int n) throws ParseException {
        if (0 <= n && n < f.getFormats().length) return;
        boolean t = false;
        try { f.setFormat(n, g); } catch (ArrayIndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void wrong_formatsAreCopies(MessageFormat f, Format g) throws ParseException {
        if (f.getFormats().length != 2) return;
        f.setFormat(0, g);
        /*@ nullable */ Format[] c = f.getFormats();
        c[0] = null;
        /*@ nullable */ Format[] a = f.getFormats();
        //@ check a[0] == null;
    }

    public static void setAllFormats(MessageFormat f, Format g, Format h) throws ParseException {
        if (f.getFormats().length != 2) return;
        f.setFormat(1, h);
        f.setFormats(new Format[]{ g });
        /*@ nullable */ Format[] a = f.getFormats();
        //@ check a.length == 2;
        //@ check a[0] == g & a[1] == h;
    }

    public static void byIndex(MessageFormat f, Format g) throws ParseException {
        int n = f.getFormats().length;
        f.setFormatByArgumentIndex(0, g);
        /*@ nullable */ Format[] a = f.getFormatsByArgumentIndex();
        f.setFormatsByArgumentIndex(a);
        int m = f.getFormats().length;
        //@ check m == n;
    }

    public static void overrides(MessageFormat f, StringBuffer b) throws ParseException {
        Object[] a = { "x" };
        StringBuffer r = f.format((Object)a, b, new FieldPosition(0));
        AttributedCharacterIterator i = f.formatToCharacterIterator(a);
        int h = f.hashCode();
        int k = f.hashCode();
        //@ check r == b & i != null & h == k;
    }
}
