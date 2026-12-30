import java.text.*;

public class TestFormat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws ParseException {
        format(NumberFormat.getInstance(java.util.Locale.ROOT), 12);
        wrong_format_1(NumberFormat.getInstance(java.util.Locale.ROOT), 12);
        wrong_format_2(NumberFormat.getInstance(java.util.Locale.ROOT), 12);
        wrong_format_3(NumberFormat.getInstance(java.util.Locale.ROOT), 12);
        parse(NumberFormat.getInstance(java.util.Locale.ROOT));
        wrong_parse(NumberFormat.getInstance(java.util.Locale.ROOT));
        subclass();
        wrong_subclass();
        field("x");
        wrong_field("x");
        System.out.println("DONE");
    }

    static class MyFormat extends Format {
        //@ public normal_behavior
        //@   ensures true;
        //@ pure
        public MyFormat() { }
        public StringBuffer format(/*@ nullable */ Object obj, StringBuffer toAppendTo, FieldPosition pos) { return toAppendTo; }
        public /*@ nullable */ Object parseObject(String source, ParsePosition pos) { return null; }
    }

    static class MyField extends Format.Field {
        //@ public normal_behavior
        //-RAC@   ensures this.name == name;
        //@ pure
        public MyField(String name) { super(name); }

        //@ public normal_behavior
        //-RAC@   ensures \result == name;
        //@ spec_pure
        public String theName() { return getName(); }
    }

    public static void format(Format f, Object o) throws ParseException {
        String s = f.format(o);
        //@ check s != null;
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(o, b, new FieldPosition(0));
        //@ check c == b;
        AttributedCharacterIterator i = f.formatToCharacterIterator(o);
        //@ check i != null;
    }

    public static void parse(Format f) throws ParseException {
        /*@ nullable */ Object o = f.parseObject("12");
        o = f.parseObject("12", new ParsePosition(0));
        Object c = f.clone();
        //@ check c != f;
    }

    public static void wrong_format_1(Format f, Object o) throws ParseException {
        String s = f.format(o);
        //@ check s == null;
    }

    public static void wrong_format_2(Format f, Object o) throws ParseException {
        String s = f.format(o);
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(o, b, new FieldPosition(0));
        //@ check c != b;
    }

    public static void wrong_format_3(Format f, Object o) throws ParseException {
        String s = f.format(o);
        StringBuffer b = new StringBuffer();
        StringBuffer c = f.format(o, b, new FieldPosition(0));
        AttributedCharacterIterator i = f.formatToCharacterIterator(o);
        //@ check i == null;
    }

    public static void wrong_parse(Format f) throws ParseException {
        /*@ nullable */ Object o = f.parseObject("12");
        o = f.parseObject("12", new ParsePosition(0));
        Object c = f.clone();
        //@ check c == f;
    }

    public static void subclass() throws ParseException {
        Format f = new MyFormat();
        Object c = f.clone();
        //@ check c != f;
    }

    public static void field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n == s;
    }

    public static void wrong_subclass() throws ParseException {
        Format f = new MyFormat();
        Object c = f.clone();
        //@ check c == f;
    }

    public static void wrong_field(String s) throws ParseException {
        MyField f = new MyField(s);
        String n = f.theName();
        //@ check n != s;
    }
}
