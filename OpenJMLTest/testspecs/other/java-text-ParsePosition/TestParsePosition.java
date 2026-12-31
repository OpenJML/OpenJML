import java.text.ParsePosition;

public class TestParsePosition {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        setters();
        wrong_setters_1();
        wrong_setters_2();
        wrong_setters_3();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
        wrong_equality_5();
        text(1);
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

    public static void wrong_construct_1() {
        ParsePosition p = new ParsePosition(5);
        //@ check p.getIndex() != 5;
    }

    public static void wrong_construct_2() {
        ParsePosition p = new ParsePosition(5);
        //@ check p.getErrorIndex() != -1;
    }

    public static void wrong_setters_1() {
        ParsePosition p = new ParsePosition(0);
        p.setIndex(7);
        //@ check !(p.getIndex() == 7 && p.getErrorIndex() == -1);
    }

    public static void wrong_setters_2() {
        ParsePosition p = new ParsePosition(0);
        p.setIndex(7);
        p.setErrorIndex(3);
        //@ check !(p.getIndex() == 7 && p.getErrorIndex() == 3);
    }

    public static void wrong_setters_3() {
        ParsePosition p = new ParsePosition(0);
        p.setIndex(7);
        p.setErrorIndex(3);
        p.setIndex(-2);
        //@ check !(p.getIndex() == -2 && p.getErrorIndex() == 3);
    }

    public static void wrong_equality_1() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !(e && p.hashCode() == q.hashCode());
    }

    public static void wrong_equality_2() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !(p.hashCode() == ((-1 << 16) | 4));
    }

    public static void wrong_equality_3() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        q.setErrorIndex(1);
        e = p.equals(q);
        //@ check e;
    }

    public static void wrong_equality_4() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        q.setErrorIndex(1);
        e = p.equals(q);
        e = p.equals(null);
        //@ check e;
    }

    public static void wrong_equality_5() {
        ParsePosition p = new ParsePosition(4);
        ParsePosition q = new ParsePosition(4);
        boolean e = p.equals(q); // equals is not pure (#8)
        q.setErrorIndex(1);
        e = p.equals(q);
        e = p.equals(null);
        e = p.equals("x");
        //@ check e;
    }

    public static void text(int n) {
        ParsePosition p = new ParsePosition(n);
        String s = p.toString();
        p.setIndex(2);
        String t = p.toString();
        int i = p.getIndex();
        //@ check i == 2 & t != null;
    }
}
