import java.text.*;

public class TestAnnotation {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        value("x");
        wrong_value_1("x");
        wrong_value_2("x");
        nullValue();
        wrong_nullValue();
        System.out.println("DONE");
    }

    public static void value(Object o) {
        Annotation a = new Annotation(o);
        //@ check a.getValue() == o;
        String s = a.toString();
        //@ check s != null;
    }

    public static void nullValue() {
        Annotation a = new Annotation(null);
        //@ check a.getValue() == null;
    }

    public static void wrong_value_1(Object o) {
        Annotation a = new Annotation(o);
        //@ check a.getValue() != o;
    }

    public static void wrong_value_2(Object o) {
        Annotation a = new Annotation(o);
        String s = a.toString();
        //@ check s == null;
    }

    public static void wrong_nullValue() {
        Annotation a = new Annotation(null);
        //@ check a.getValue() != null;
    }
}
