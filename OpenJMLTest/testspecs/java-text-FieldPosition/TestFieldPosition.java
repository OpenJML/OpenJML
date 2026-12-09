import java.text.DateFormat;
import java.text.FieldPosition;

public class TestFieldPosition {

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
        FieldPosition p = new FieldPosition(3);
        //@ check p.getField() == 3 && p.getFieldAttribute() == null;
        //@ check p.getBeginIndex() == 0 && p.getEndIndex() == 0;
        FieldPosition q = new FieldPosition(null, 5);
        //@ check q.getField() == 5 && q.getFieldAttribute() == null;
    }

    public static void setters() {
        FieldPosition p = new FieldPosition(1);
        p.setBeginIndex(4);
        p.setEndIndex(9);
        //@ check p.getBeginIndex() == 4 && p.getEndIndex() == 9 && p.getField() == 1;
    }

    public static void equality() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check e;
        //@ check p.hashCode() == (2 << 24);
        q.setEndIndex(1);
        e = p.equals(q);
        //@ check !e;
        e = p.equals("x");
        //@ check !e;
    }

    public static void wrong_construct() {
        FieldPosition p = new FieldPosition(3);
        //@ check !(p.getField() == 3 && p.getFieldAttribute() == null);
        //@ check !(p.getBeginIndex() == 0 && p.getEndIndex() == 0);
        FieldPosition q = new FieldPosition(null, 5);
        //@ check !(q.getField() == 5 && q.getFieldAttribute() == null);
    }

    public static void wrong_setters() {
        FieldPosition p = new FieldPosition(1);
        p.setBeginIndex(4);
        p.setEndIndex(9);
        //@ check !(p.getBeginIndex() == 4 && p.getEndIndex() == 9 && p.getField() == 1);
    }

    public static void wrong_equality() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !e;
        //@ check !(p.hashCode() == (2 << 24));
        q.setEndIndex(1);
        e = p.equals(q);
        //@ check e;
        e = p.equals("x");
        //@ check e;
    }
}
