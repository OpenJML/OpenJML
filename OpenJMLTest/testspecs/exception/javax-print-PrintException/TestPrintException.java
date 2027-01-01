import javax.print.*;

public class TestPrintException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        construct_String_Exception("m", new Exception("c"));
        construct_String_Exception(null, new Exception("c"));
        construct_String_Exception("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        PrintException obj = new PrintException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String s) {
        PrintException obj = new PrintException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Exception(/*@ nullable */ Exception e) {
        PrintException obj = new PrintException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (e == null) == (msg0 == null);
        //@ check obj.getCause() == e;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void construct_String_Exception(/*@ nullable */ String s, /*@ nullable */ Exception e) {
        PrintException obj = new PrintException(s, e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        //@ check obj.getCause() == e;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == e;
    }

    public static void constant() {
        Exception obj = new PrintException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
