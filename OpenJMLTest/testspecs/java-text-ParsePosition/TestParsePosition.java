import java.text.ParsePosition;

public class TestParsePosition {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        setters();
        wrong_setters();
        equality();
        wrong_equality();
        System.out.println("DONE");
    }

    public static void construct() {
        ParsePosition p = new ParsePosition(5);
        //@ check p.getIndex() == 5;
        //@ check p.getErrorIndex() == -1;
    }

    public static void setters() {
        ParsePosition p = new ParsePosition(0);
        p.setIndex(7);
        //@ check p.getIndex() == 7 && p.getErrorIndex() == -1;
        p.setErrorIndex(3);
        //@ check p.getIndex() == 7 && p.getErrorIndex() == 3;
        p.setIndex(-2);
        //@ check p.getIndex() == -2 && p.getErrorIndex() == 3;
    }

    public static void equality() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check e && p.hashCode() == q.hashCode();
        //@ check p.hashCode() == ((-1 << 16) | 4);
        q.setErrorIndex(1);
        e = p.equals(q);
        //@ check !e;
        e = p.equals(null);
        //@ check !e;
        e = p.equals("x");
        //@ check !e;
    }

    public static void wrong_construct() {
        ParsePosition p = new ParsePosition(5);
        //@ check p.getIndex() != 5;
        //@ check p.getErrorIndex() != -1;
    }

    public static void wrong_setters() {
        ParsePosition p = new ParsePosition(0);
        p.setIndex(7);
        //@ check !(p.getIndex() == 7 && p.getErrorIndex() == -1);
        p.setErrorIndex(3);
        //@ check !(p.getIndex() == 7 && p.getErrorIndex() == 3);
        p.setIndex(-2);
        //@ check !(p.getIndex() == -2 && p.getErrorIndex() == 3);
    }

    public static void wrong_equality() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !(e && p.hashCode() == q.hashCode());
        //@ check !(p.hashCode() == ((-1 << 16) | 4));
        q.setErrorIndex(1);
        e = p.equals(q);
        //@ check e;
        e = p.equals(null);
        //@ check e;
        e = p.equals("x");
        //@ check e;
    }
}
