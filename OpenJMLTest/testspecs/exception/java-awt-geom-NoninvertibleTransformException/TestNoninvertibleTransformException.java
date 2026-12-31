import java.awt.geom.*;

public class TestNoninvertibleTransformException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String s) {
        NoninvertibleTransformException obj = new NoninvertibleTransformException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        java.lang.Exception obj = new NoninvertibleTransformException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
