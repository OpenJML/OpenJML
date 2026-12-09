import java.util.*;

public class TestInputMismatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        wrong_construct_noargs();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        InputMismatchException e0 = new InputMismatchException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NoSuchElementException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        InputMismatchException e0 = new InputMismatchException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InputMismatchException e1 = new InputMismatchException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        InputMismatchException e0 = new InputMismatchException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        NoSuchElementException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        InputMismatchException e0 = new InputMismatchException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        InputMismatchException e1 = new InputMismatchException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
