import java.util.*;

public class TestConcurrentModificationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_construct_String_Throwable();
        wrong_construct_Throwable();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        ConcurrentModificationException e2 = new ConcurrentModificationException("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ConcurrentModificationException e1 = new ConcurrentModificationException((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        ConcurrentModificationException e2 = new ConcurrentModificationException("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ConcurrentModificationException e1 = new ConcurrentModificationException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
