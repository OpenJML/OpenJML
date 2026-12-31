import java.rmi.*;

public class TestServerError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Error("m", new Error("c"));
        construct_String_Error(null, new Error("c"));
        construct_String_Error("m", null);
        System.out.println("DONE");
    }

    public static void construct_String_Error(/*@ nullable */ String s, /*@ nullable */ Error err) {
        ServerError obj = new ServerError(s, err);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == err;
        //@ check err == null ==> ((s == null ? msg0 == null : s.equals(msg0)));
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == err;
    }
}
