import java.util.*;

public class TestNoSuchElementException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String_Throwable();
        construct_Throwable();
        construct_String();
        wrong_construct_noargs();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        NoSuchElementException e1 = new NoSuchElementException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        NoSuchElementException e2 = new NoSuchElementException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        NoSuchElementException e1 = new NoSuchElementException((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NoSuchElementException e1 = new NoSuchElementException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException s = e0;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        NoSuchElementException e1 = new NoSuchElementException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        NoSuchElementException e2 = new NoSuchElementException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        NoSuchElementException e1 = new NoSuchElementException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        NoSuchElementException e0 = new NoSuchElementException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        NoSuchElementException e1 = new NoSuchElementException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
