import java.text.*;
import java.util.*;

public class TestSimpleDateFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        construct(new Date());
        patterns(new SimpleDateFormat("yyyy"), Calendar.getInstance());
        symbols(new SimpleDateFormat("yyyy"));
        wrong_symbols(new SimpleDateFormat("yyyy"));
        equality(new SimpleDateFormat("yyyy"));
        wrong_equality(new SimpleDateFormat("yyyy"));
        withSymbols();
        wrong_withSymbols();
        parsing(new SimpleDateFormat("yyyy"), "x");
        wrong_parsing(new SimpleDateFormat("yyyy"), "x");
        wrong_construct(new Date());
        wrong_patterns(new SimpleDateFormat("yyyy"));
        getSetPattern("yyyy", "MM");
        getSetCentury(new SimpleDateFormat("yy"), new java.util.Date(0), new java.util.Date(5));
        centuryCopied(new SimpleDateFormat("yy"));
        overrides(new SimpleDateFormat("yyyy", java.util.Locale.ROOT), new java.util.Date(0), new StringBuffer());
        System.out.println("DONE");
    }

    public static void construct(Date d) throws ParseException {
        SimpleDateFormat f = new SimpleDateFormat("yyyy", Locale.ROOT);
        String s = f.format(d);
        int n = s.length();
        Date e = f.parse("2020");
        long t = e.getTime();
        SimpleDateFormat g = new SimpleDateFormat();
        //@ check f != g;
    }

    public static void patterns(SimpleDateFormat f, Calendar c) throws ParseException {
        f.setCalendar(c);
        f.applyPattern("yy");
        String p = f.toPattern();
        int n = p.length();
        f.applyLocalizedPattern(f.toLocalizedPattern());
        //@ check f.getCalendar() == c;
    }

    public static void symbols(SimpleDateFormat f) throws ParseException {
        DateFormatSymbols a = f.getDateFormatSymbols(), b = f.getDateFormatSymbols();
        //@ check a != b;
        f.setDateFormatSymbols(a);
        Date s = f.get2DigitYearStart();
        f.set2DigitYearStart(s);
    }

    public static void equality(SimpleDateFormat f) throws ParseException {
        boolean b = f.equals(f), c = f.equals(null);
        Object k = f.clone();
        //@ check b & !c & k != f;
    }

    public static void wrong_symbols(SimpleDateFormat f) throws ParseException {
        DateFormatSymbols a = f.getDateFormatSymbols(), b = f.getDateFormatSymbols();
        //@ check a == b;
        f.setDateFormatSymbols(a);
        Date s = f.get2DigitYearStart();
        f.set2DigitYearStart(s);
    }

    public static void wrong_equality(SimpleDateFormat f) throws ParseException {
        boolean b = f.equals(f), c = f.equals(null);
        Object k = f.clone();
        //@ check !(b & !c & k != f);
    }

    public static void withSymbols() throws ParseException {
        SimpleDateFormat f = new SimpleDateFormat("yyyy", DateFormatSymbols.getInstance(java.util.Locale.US));
        java.util.Calendar c = f.getCalendar();
        //@ check c != null;
    }

    public static void parsing(SimpleDateFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ java.util.Date d = f.parse(s, p);
        if (d != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_withSymbols() throws ParseException {
        SimpleDateFormat f = new SimpleDateFormat("yyyy", DateFormatSymbols.getInstance(java.util.Locale.US));
        java.util.Calendar c = f.getCalendar();
        //@ check c == null;
    }

    public static void wrong_parsing(SimpleDateFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ java.util.Date d = f.parse(s, p);
        if (d != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void wrong_construct(Date d) throws ParseException {
        SimpleDateFormat f = new SimpleDateFormat("yyyy", Locale.ROOT);
        Date e = f.parse("2020");
        long t = e.getTime();
        //@ check t == 0;
    }

    public static void wrong_patterns(SimpleDateFormat f) throws ParseException {
        f.applyPattern("yy");
        int n = f.toPattern().length();
        //@ check n == 0;
    }

    public static void getSetPattern(String p, String q) throws ParseException {
        SimpleDateFormat f = new SimpleDateFormat(p);
        String a = f.toPattern();
        f.applyPattern(q);
        String b = f.toPattern();
        f.applyPattern(a);
        String c = f.toPattern();
        //@ check a == p & b == q & c == p;
    }

    public static void getSetCentury(SimpleDateFormat f, java.util.Date a, java.util.Date b) throws ParseException {
        long m = a.getTime(), n = b.getTime();
        f.set2DigitYearStart(a);
        java.util.Date p = f.get2DigitYearStart();
        long i = p.getTime();
        f.set2DigitYearStart(b);
        java.util.Date q = f.get2DigitYearStart();
        long j = q.getTime();
        //@ check i == m & j == n;
    }

    public static void centuryCopied(SimpleDateFormat f) throws ParseException {
        java.util.Date a = new java.util.Date(0);
        f.set2DigitYearStart(a);
        a.setTime(5);
        java.util.Date p = f.get2DigitYearStart();
        long i = p.getTime();
        //@ check i == 0;
    }

    public static void overrides(SimpleDateFormat f, java.util.Date d, StringBuffer b) throws ParseException {
        StringBuffer r = f.format(d, b, new FieldPosition(0));
        AttributedCharacterIterator i = f.formatToCharacterIterator(d);
        int h = f.hashCode();
        int k = f.hashCode();
        //@ check r == b & i != null;
        //+RAC@ check h == k; // ESC does not prove it
    }
}
