import java.beans.*;

public class TestIntrospectionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String mess) {
        IntrospectionException obj = new IntrospectionException(mess);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (mess == null ? msg0 == null : mess.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new IntrospectionException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
