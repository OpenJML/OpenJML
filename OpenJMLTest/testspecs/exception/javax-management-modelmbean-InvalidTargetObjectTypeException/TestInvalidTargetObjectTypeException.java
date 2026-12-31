import javax.management.modelmbean.*;

public class TestInvalidTargetObjectTypeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Exception_String(new Exception("c"), "m");
        construct_Exception_String(null, "m");
        construct_Exception_String(new Exception("c"), null);
        message("abc");
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        InvalidTargetObjectTypeException obj = new InvalidTargetObjectTypeException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("InvalidTargetObjectTypeException: ");
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String s) {
        InvalidTargetObjectTypeException obj = new InvalidTargetObjectTypeException(s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_Exception_String(/*@ nullable */ Exception e, /*@ nullable */ String s) {
        InvalidTargetObjectTypeException obj = new InvalidTargetObjectTypeException(e, s);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void message(String s) {
        InvalidTargetObjectTypeException e = new InvalidTargetObjectTypeException(s);
        String msg = e.getMessage();
        //@ check msg.length() == 34 + s.length();
    }
}
