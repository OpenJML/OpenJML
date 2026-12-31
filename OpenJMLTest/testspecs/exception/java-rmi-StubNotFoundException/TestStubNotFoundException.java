import java.rmi.*;

public class TestStubNotFoundException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_String_Exception("m", new Exception("c"));
        construct_String_Exception(null, new Exception("c"));
        construct_String_Exception("m", null);
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String s) {
        StubNotFoundException obj = new StubNotFoundException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == null;
    }

    public static void construct_String_Exception(/*@ nullable */ String s, /*@ nullable */ Exception ex) {
        StubNotFoundException obj = new StubNotFoundException(s, ex);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == ex;
        //@ check ex == null ==> ((s == null ? msg0 == null : s.equals(msg0)));
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == ex;
    }
}
