import java.text.DateFormat;
import java.text.FieldPosition;

public class TestFieldPosition {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        setters();
        wrong_setters();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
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

    public static void wrong_construct_1() {
        FieldPosition p = new FieldPosition(3);
        //@ check !(p.getField() == 3 && p.getFieldAttribute() == null);
    }

    public static void wrong_construct_2() {
        FieldPosition p = new FieldPosition(3);
        //@ check !(p.getBeginIndex() == 0 && p.getEndIndex() == 0);
    }

    public static void wrong_construct_3() {
        FieldPosition q = new FieldPosition(null, 5);
        //@ check !(q.getField() == 5 && q.getFieldAttribute() == null);
    }

    public static void wrong_setters() {
        FieldPosition p = new FieldPosition(1);
        p.setBeginIndex(4);
        p.setEndIndex(9);
        //@ check !(p.getBeginIndex() == 4 && p.getEndIndex() == 9 && p.getField() == 1);
    }

    public static void wrong_equality_1() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !e;
    }

    public static void wrong_equality_2() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        //@ check !(p.hashCode() == (2 << 24));
    }

    public static void wrong_equality_3() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        q.setEndIndex(1);
        e = p.equals(q);
        //@ check e;
    }

    public static void wrong_equality_4() {
        FieldPosition p = new FieldPosition(2);
        FieldPosition q = new FieldPosition(2);
        boolean e = p.equals(q); // equals is not pure (#8)
        q.setEndIndex(1);
        e = p.equals(q);
        e = p.equals("x");
        //@ check e;
    }
}
