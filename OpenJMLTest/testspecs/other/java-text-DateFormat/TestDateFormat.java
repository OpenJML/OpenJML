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
        badStyle();
        wrong_badStyle();
        equality(DateFormat.getInstance());
        wrong_equality(DateFormat.getInstance());
        badField();
        wrong_badField();
        subclass();
        wrong_subclass();
        field(3);
        wrong_field(3);
        instances();
        wrong_instances_1();
        wrong_instances_2();
        wrong_instances_3();
        badStyles();
        wrong_badStyles_1();
        wrong_badStyles_2();
        wrong_badStyles_3();
        parsing(DateFormat.getDateInstance(DateFormat.SHORT, java.util.Locale.US), "x");
        wrong_parsing(DateFormat.getDateInstance(DateFormat.SHORT, java.util.Locale.US), "x");
        moreInstances(java.util.Locale.US);
        wrong_moreInstances_1(java.util.Locale.US);
        wrong_moreInstances_2(java.util.Locale.US);
        wrong_fields(DateFormat.getInstance(), Calendar.getInstance());
        wrong_format(DateFormat.getInstance(), new Date());
        getSetLenient(DateFormat.getInstance(), true, false);
        getSetCalendar(DateFormat.getInstance(), java.util.Calendar.getInstance(), java.util.Calendar.getInstance());
        getSetNumberFormat(DateFormat.getInstance(), NumberFormat.getInstance(), NumberFormat.getInstance());
        sameHash(DateFormat.getInstance());
        resolve(new MyOther());
        System.out.println("DONE");
    }

    static class MyOther extends DateFormat.Field {
        //@ public behavior
        //@   signals_only IllegalArgumentException;
        //@ pure
        public MyOther() { super("a", 1); }

        //@ public behavior
        //@   assignable \nothing;
        //@   signals_only java.io.InvalidObjectException;
        public void resolve() throws java.io.InvalidObjectException { readResolve(); }
    }

    static class MyFormat extends DateFormat {
        public MyFormat() { calendar = java.util.Calendar.getInstance(); numberFormat = NumberFormat.getInstance(); }
        public StringBuffer format(java.util.Date date, StringBuffer toAppendTo, FieldPosition fieldPosition) { return toAppendTo; }
        public /*@ nullable */ java.util.Date parse(String source, ParsePosition pos) { return null; }
    }

    static class MyField extends DateFormat.Field {
        //@ public normal_behavior
        //@   ensures getCalendarField() == calendarField;
        //@ pure
        public MyField(String name, int calendarField) { super(name, calendarField); }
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

    public static void badField() throws ParseException {
        boolean thrown = false;
        try { DateFormat.Field.ofCalendarField(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_lenient(DateFormat f) throws ParseException {
        f.setLenient(false);
        //@ check f.isLenient();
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

    public static void wrong_badField() throws ParseException {
        boolean thrown = false;
        try { DateFormat.Field.ofCalendarField(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void subclass() throws ParseException {
        DateFormat f = new MyFormat();
        java.util.Calendar c = f.getCalendar();
        //@ check c != null;
    }

    public static void field(int i) throws ParseException {
        MyField f = new MyField("x", i);
        int n = f.getCalendarField();
        //@ check n == i;
    }

    public static void instances() throws ParseException {
        DateFormat a = DateFormat.getDateInstance(), b = DateFormat.getDateTimeInstance();
        //@ check a != b;
        a = DateFormat.getTimeInstance();
        b = DateFormat.getTimeInstance(DateFormat.SHORT);
        //@ check a != b;
        a = DateFormat.getDateInstance(DateFormat.LONG, java.util.Locale.US);
        b = DateFormat.getDateTimeInstance(DateFormat.LONG, DateFormat.SHORT, java.util.Locale.US);
        //@ check a != b;
    }

    public static void badStyles() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getTimeInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { DateFormat.getDateInstance(-1, java.util.Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { DateFormat.getDateTimeInstance(0, 4, java.util.Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void parsing(DateFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = f.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k == 0;
    }

    public static void wrong_subclass() throws ParseException {
        DateFormat f = new MyFormat();
        java.util.Calendar c = f.getCalendar();
        //@ check c == null;
    }

    public static void wrong_field(int i) throws ParseException {
        MyField f = new MyField("x", i);
        int n = f.getCalendarField();
        //@ check n != i;
    }

    public static void wrong_instances_1() throws ParseException {
        DateFormat a = DateFormat.getDateInstance(), b = DateFormat.getDateTimeInstance();
        //@ check a == b;
    }

    public static void wrong_instances_2() throws ParseException {
        DateFormat a = DateFormat.getDateInstance(), b = DateFormat.getDateTimeInstance();
        a = DateFormat.getTimeInstance();
        b = DateFormat.getTimeInstance(DateFormat.SHORT);
        //@ check a == b;
    }

    public static void wrong_instances_3() throws ParseException {
        DateFormat a = DateFormat.getDateInstance(), b = DateFormat.getDateTimeInstance();
        a = DateFormat.getTimeInstance();
        b = DateFormat.getTimeInstance(DateFormat.SHORT);
        a = DateFormat.getDateInstance(DateFormat.LONG, java.util.Locale.US);
        b = DateFormat.getDateTimeInstance(DateFormat.LONG, DateFormat.SHORT, java.util.Locale.US);
        //@ check a == b;
    }

    public static void wrong_badStyles_1() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getTimeInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badStyles_2() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getTimeInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { DateFormat.getDateInstance(-1, java.util.Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badStyles_3() throws ParseException {
        boolean thrown = false;
        try { DateFormat.getTimeInstance(4); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { DateFormat.getDateInstance(-1, java.util.Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { DateFormat.getDateTimeInstance(0, 4, java.util.Locale.US); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_parsing(DateFormat f, String s) throws ParseException {
        ParsePosition p = new ParsePosition(0);
        /*@ nullable */ Object o = f.parseObject(s, p);
        if (o != null) return;
        int k = p.getIndex();
        //@ check k != 0;
    }

    public static void moreInstances(java.util.Locale l) throws ParseException {
        DateFormat a = DateFormat.getTimeInstance(DateFormat.SHORT, l), b = DateFormat.getDateTimeInstance(DateFormat.SHORT, DateFormat.LONG);
        //@ check a != b;
        java.util.Locale[] k = DateFormat.getAvailableLocales();
        //@ check k != null;
    }

    public static void wrong_moreInstances_1(java.util.Locale l) throws ParseException {
        DateFormat a = DateFormat.getTimeInstance(DateFormat.SHORT, l), b = DateFormat.getDateTimeInstance(DateFormat.SHORT, DateFormat.LONG);
        //@ check a == b;
    }

    public static void wrong_moreInstances_2(java.util.Locale l) throws ParseException {
        DateFormat a = DateFormat.getTimeInstance(DateFormat.SHORT, l), b = DateFormat.getDateTimeInstance(DateFormat.SHORT, DateFormat.LONG);
        java.util.Locale[] k = DateFormat.getAvailableLocales();
        //@ check k == null;
    }

    public static void wrong_fields(DateFormat f, Calendar c) throws ParseException {
        f.setCalendar(c);
        boolean b = f.isLenient();
        //@ check !b;
    }

    public static void wrong_format(DateFormat f, Date d) throws ParseException {
        String s = f.format(d);
        int n = s.length();
        //@ check n == 0;
    }

    public static void getSetLenient(DateFormat x, boolean a, boolean b) throws ParseException {
        boolean p = x.isLenient();
        x.setLenient(a);
        boolean q = x.isLenient();
        x.setLenient(b);
        boolean r = x.isLenient();
        x.setLenient(q);
        boolean s = x.isLenient();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetCalendar(DateFormat x, java.util.Calendar a, java.util.Calendar b) throws ParseException {
        java.util.Calendar p = x.getCalendar();
        x.setCalendar(a);
        java.util.Calendar q = x.getCalendar();
        x.setCalendar(b);
        java.util.Calendar r = x.getCalendar();
        x.setCalendar(q);
        java.util.Calendar s = x.getCalendar();
        //@ check q == a & r == b & s == a;
    }

    public static void getSetNumberFormat(DateFormat x, NumberFormat a, NumberFormat b) throws ParseException {
        NumberFormat p = x.getNumberFormat();
        x.setNumberFormat(a);
        NumberFormat q = x.getNumberFormat();
        x.setNumberFormat(b);
        NumberFormat r = x.getNumberFormat();
        x.setNumberFormat(q);
        NumberFormat s = x.getNumberFormat();
        //@ check q == a & r == b & s == a;
    }

    public static void sameHash(DateFormat x) throws ParseException {
        int h = x.hashCode();
        int k = x.hashCode();
        //+RAC@ check h == k;
    }

    public static void resolve(MyOther f) throws ParseException {
        boolean thrown = false;
        try { f.resolve(); } catch (java.io.InvalidObjectException e) { thrown = true; }
        //+RAC@ check thrown;
    }
}
