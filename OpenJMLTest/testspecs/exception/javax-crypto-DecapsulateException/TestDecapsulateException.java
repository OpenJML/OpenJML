import javax.crypto.*;

public class TestDecapsulateException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String message) {
        DecapsulateException obj = new DecapsulateException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
        DecapsulateException obj = new DecapsulateException(message, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        java.security.GeneralSecurityException obj = new DecapsulateException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
