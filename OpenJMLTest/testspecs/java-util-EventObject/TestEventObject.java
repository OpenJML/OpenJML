import java.util.EventObject;

public class TestEventObject {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        source();
        nullSource();
        System.out.println("DONE");
    }

    public static void source() {
        Object src = new Object();
        EventObject e = new EventObject(src);
        //@ assert e.getSource() == src;
        String s = e.toString();
        //@ assert s != null;
    }

    public static void nullSource() {
        try {
            new EventObject(null);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
