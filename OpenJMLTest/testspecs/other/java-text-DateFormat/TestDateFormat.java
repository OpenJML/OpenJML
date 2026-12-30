import java.text.*;
import java.util.*;

public class TestDateFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        fields(DateFormat.getInstance(), Calendar.getInstance(), NumberFormat.getInstance());
        lenient(DateFormat.getInstance());
        wrong_lenient(DateFormat.getInstance());
        format(DateFormat.getInstance(), new Date());
        parse(DateFormat.getInstance(), DateFormat.getInstance().format(new Date(0)));
        badObject(DateFormat.getInstance());
        instances();
        wrong_instances_1();
        wrong_instances_2();
        wrong_instances_3();
        badStyle();
        wrong_badStyle();
        equality(DateFormat.getInstance());
        wrong_equality(DateFormat.getInstance());
        field();
        wrong_field();
        badField();
        wrong_badField();
        System.out.println("DONE");
    }

    public static void fields(DateFormat f, Calendar c, NumberFormat n) throws ParseException {
        f.setCalendar(c);
        f.setNumberFormat(n);
        f.setLenient(false);
        TimeZone z = f.getTimeZone();
        f.setTimeZone(z);
        //@ check f.getCalendar() == c & f.getNumberFormat() == n;
    }

    public static void lenient(DateFormat f) throws ParseException {
        f.setLenient(false);
        //@ check !f.isLenient();
    }

    public static void format(DateFormat f, Date d) throws ParseException {
        String s = f.format(d);
        StringBuffer b = new StringBuffer(), c = f.format(d, b, new FieldPosition(0));
        //@ check c == b;
    }

    public static void parse(DateFormat f, String s) throws ParseException {
        Date e = f.parse(s);
        long t = e.getTime();
        /*@ nullable */ Date g = f.parse("?", new ParsePosition(0));
    }

    public static void badObject(DateFormat f) throws ParseException {
        boolean thrown = false;
        try { f.format("x", new StringBuffer(), new FieldPosition(0)); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void instances() throws ParseException {
        DateFormat f = DateFormat.getDateInstance(DateFormat.SHORT), g = DateFormat.getTimeInstance(DateFormat.LONG, Locale.ROOT);
        //@ check f != g;
        g = DateFormat.getDateTimeInstance(DateFormat.FULL, DateFormat.DEFAULT);
        //@ check f != g;
        Locale[] l = DateFormat.getAvailableLocales();
        //@ check l != null;
    }

    public static void badStyle() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getDateInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void equality(DateFormat f) throws ParseException {
        boolean b = f.equals(f), c = f.equals(null);
        Object k = f.clone();
        //@ check b & !c & k != f;
    }

    public static void field() throws ParseException {
        /*@ nullable */ DateFormat.Field f = DateFormat.Field.ofCalendarField(Calendar.YEAR);
        int n = DateFormat.Field.ERA.getCalendarField();
        //@ check n == DateFormat.Field.ERA.getCalendarField();
    }

    public static void badField() throws ParseException {
        boolean thrown = false;
        try { DateFormat.Field.ofCalendarField(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_lenient(DateFormat f) throws ParseException {
        f.setLenient(false);
        //@ check f.isLenient();
    }

    public static void wrong_instances_1() throws ParseException {
        DateFormat f = DateFormat.getDateInstance(DateFormat.SHORT), g = DateFormat.getTimeInstance(DateFormat.LONG, Locale.ROOT);
        //@ check f == g;
    }

    public static void wrong_instances_2() throws ParseException {
        DateFormat f = DateFormat.getDateInstance(DateFormat.SHORT), g = DateFormat.getTimeInstance(DateFormat.LONG, Locale.ROOT);
        g = DateFormat.getDateTimeInstance(DateFormat.FULL, DateFormat.DEFAULT);
        //@ check f == g;
    }

    public static void wrong_instances_3() throws ParseException {
        DateFormat f = DateFormat.getDateInstance(DateFormat.SHORT), g = DateFormat.getTimeInstance(DateFormat.LONG, Locale.ROOT);
        g = DateFormat.getDateTimeInstance(DateFormat.FULL, DateFormat.DEFAULT);
        Locale[] l = DateFormat.getAvailableLocales();
        //@ check l == null;
    }

    public static void wrong_badStyle() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getDateInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_equality(DateFormat f) throws ParseException {
        boolean b = f.equals(f), c = f.equals(null);
        Object k = f.clone();
        //@ check !(b & !c & k != f);
    }

    public static void wrong_field() throws ParseException {
        /*@ nullable */ DateFormat.Field f = DateFormat.Field.ofCalendarField(Calendar.YEAR);
        int n = DateFormat.Field.ERA.getCalendarField();
        //@ check n != DateFormat.Field.ERA.getCalendarField();
    }

    public static void wrong_badField() throws ParseException {
        boolean thrown = false;
        try { DateFormat.Field.ofCalendarField(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
