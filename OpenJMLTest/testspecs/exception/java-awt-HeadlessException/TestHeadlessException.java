import java.awt.*;

public class TestHeadlessException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        HeadlessException obj = new HeadlessException();
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        HeadlessException obj = new HeadlessException(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg != null ==> msg0 != null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
