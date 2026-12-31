import javax.security.sasl.*;

public class TestAuthenticationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        AuthenticationException obj = new AuthenticationException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String detail) {
        AuthenticationException obj = new AuthenticationException(detail);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (detail == null ? msg0 == null : detail.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Throwable(/*@ nullable */ String detail, /*@ nullable */ Throwable ex) {
        AuthenticationException obj = new AuthenticationException(detail, ex);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check ex == null ==> ((detail == null ? msg0 == null : detail.equals(msg0)));
        //@ check ex == null ==> obj.getCause() == null;
        //@ check ex != null ==> ((detail == null ? msg0 == null : detail.equals(msg0)));
        //@ check ex != null ==> obj.getCause() == ex;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check (ex == null ==> (!thrown && obj.getCause() == c2)) && (ex != null ==> (thrown && obj.getCause() == ex));
    }

    public static void constant() {
        SaslException obj = new AuthenticationException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
