import java.util.EventObject;

public class TestEventObject {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        source();
        wrong_source_1();
        wrong_source_2();
        nullSource();
        System.out.println("DONE");
    }

    public static void source() {
        Object src = new Object();
        EventObject e = new EventObject(src);
        //@ check e.getSource() == src;
        String s = e.toString();
        //@ check s != null;
    }

    public static void nullSource() {
        try {
            new EventObject(null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_source_1() {
        Object src = new Object();
        EventObject e = new EventObject(src);
        //@ check e.getSource() != src;
    }

    public static void wrong_source_2() {
        Object src = new Object();
        EventObject e = new EventObject(src);
        String s = e.toString();
        //@ check s == null;
    }
}
