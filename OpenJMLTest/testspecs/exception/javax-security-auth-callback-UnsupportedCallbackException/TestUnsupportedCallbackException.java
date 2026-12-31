import javax.security.auth.callback.*;

public class TestUnsupportedCallbackException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Callback(new javax.security.auth.callback.NameCallback("p"));
        construct_Callback(null);
        construct_Callback_String(new javax.security.auth.callback.NameCallback("p"), "m");
        construct_Callback_String(null, "m");
        construct_Callback_String(new javax.security.auth.callback.NameCallback("p"), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_Callback(/*@ nullable */ Callback callback) {
        UnsupportedCallbackException obj = new UnsupportedCallbackException(callback);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getCallback() == callback;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Callback_String(/*@ nullable */ Callback callback, /*@ nullable */ String msg) {
        UnsupportedCallbackException obj = new UnsupportedCallbackException(callback, msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getCallback() == callback;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new UnsupportedCallbackException((Callback) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
