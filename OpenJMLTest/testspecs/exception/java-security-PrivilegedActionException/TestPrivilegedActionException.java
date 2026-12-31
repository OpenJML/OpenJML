import java.security.*;

public class TestPrivilegedActionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        exception(new Exception("c"));
        exception(null);
        System.out.println("DONE");
    }

    public static void construct_Exception(/*@ nullable */ Exception exception) {
        PrivilegedActionException obj = new PrivilegedActionException(exception);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == exception;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == exception;
    }

    public static void exception(/*@ nullable */ Exception c) {
        PrivilegedActionException obj = new PrivilegedActionException(c);
        /*@ nullable */ Exception x = obj.getException();
        //@ check x == c;
        String s = obj.toString();
        //@ check s != null;
    }
}
