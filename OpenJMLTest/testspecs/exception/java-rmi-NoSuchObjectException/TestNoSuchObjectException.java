import java.rmi.*;

public class TestNoSuchObjectException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String s) {
        NoSuchObjectException obj = new NoSuchObjectException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == null;
    }
}
