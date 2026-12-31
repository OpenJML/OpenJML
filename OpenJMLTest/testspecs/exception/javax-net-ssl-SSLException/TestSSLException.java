import javax.net.ssl.*;

public class TestSSLException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String reason) {
        SSLException obj = new SSLException(reason);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (reason == null ? msg0 == null : reason.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
        SSLException obj = new SSLException(message, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        SSLException obj = new SSLException(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        java.io.IOException obj = new SSLException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
