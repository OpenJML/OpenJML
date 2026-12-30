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
        field();
        wrong_field();
        System.out.println("DONE");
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

    public static void field() throws ParseException {
        Format.Field x = NumberFormat.Field.SIGN;
        //@ check x != null;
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

    public static void wrong_field() throws ParseException {
        Format.Field x = NumberFormat.Field.SIGN;
        //@ check x == null;
    }
}
