import java.util.*;

public class TestIllformedLocaleException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all();
        System.out.println("DONE");
    }

    public static void construct_all() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getErrorIndex() == -1;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2.equals("m");
        //@ check e1.getErrorIndex() == -1;
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        /*@ nullable */ String msg3 = e2.getMessage(); //@ check msg3 == null;
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        /*@ nullable */ String msg4 = e3.getMessage(); //@ check msg4 != null;
        //@ check e3.getErrorIndex() == 5;
        //@ check e3.getCause() == null;
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        /*@ nullable */ String msg5 = e4.getMessage(); //@ check msg5 != null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_all() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check msg6 != null;
        //@ check !(e0.getErrorIndex() == -1);
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        /*@ nullable */ String msg7 = e1.getMessage(); //@ check !msg7.equals("m");
        //@ check !(e1.getErrorIndex() == -1);
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        /*@ nullable */ String msg8 = e2.getMessage(); //@ check msg8 != null;
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        /*@ nullable */ String msg9 = e3.getMessage(); //@ check msg9 == null;
        //@ check e3.getErrorIndex() != 5;
        //@ check e3.getCause() != null;
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        /*@ nullable */ String msg10 = e4.getMessage(); //@ check msg10 == null;
        RuntimeException s = e0;
    }
}
