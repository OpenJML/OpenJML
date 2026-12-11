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
        //@ check e0.getMessage() == null;
        //@ check e0.getErrorIndex() == -1;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        //@ check e1.getMessage() == "m";
        //@ check e1.getErrorIndex() == -1;
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        //@ check e2.getMessage() == null;
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        //@ check e3.getMessage() != null;
        //@ check e3.getErrorIndex() == 5;
        //@ check e3.getCause() == null;
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        //@ check e4.getMessage() != null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_all() {
        Throwable c2 = new RuntimeException();
        IllformedLocaleException e0 = new IllformedLocaleException();
        //@ check e0.getMessage() != null;
        //@ check !(e0.getErrorIndex() == -1);
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IllformedLocaleException e1 = new IllformedLocaleException("m");
        //@ check e1.getMessage() != "m";
        //@ check !(e1.getErrorIndex() == -1);
        IllformedLocaleException e2 = new IllformedLocaleException((String) null);
        //@ check e2.getMessage() != null;
        IllformedLocaleException e3 = new IllformedLocaleException("m", 5);
        //@ check e3.getMessage() == null;
        //@ check e3.getErrorIndex() != 5;
        //@ check e3.getCause() != null;
        IllformedLocaleException e4 = new IllformedLocaleException(null, 5);
        //@ check e4.getMessage() == null;
        RuntimeException s = e0;
    }
}
