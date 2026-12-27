import java.util.*;

public class TestConcurrentModificationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_Throwable();
        construct_String_Throwable();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_construct_Throwable();
        wrong_construct_String_Throwable();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException(c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ConcurrentModificationException e1 = new ConcurrentModificationException((Throwable) null);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m", c);
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check msg6.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null, c);
        /*@ nullable */ String msg7 = e1.getMessage(); //@ check msg7 == null;
        //@ check e1.getCause() == c;
        ConcurrentModificationException e2 = new ConcurrentModificationException("m", (Throwable) null);
        /*@ nullable */ String msg8 = e2.getMessage(); //@ check msg8.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException();
        /*@ nullable */ String msg9 = e0.getMessage(); //@ check msg9 != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        RuntimeException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m");
        /*@ nullable */ String msg10 = e0.getMessage(); //@ check !msg10.equals("m");
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null);
        /*@ nullable */ String msg11 = e1.getMessage(); //@ check msg11 != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException(c);
        /*@ nullable */ String msg12 = e0.getMessage(); //@ check msg12 == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ConcurrentModificationException e1 = new ConcurrentModificationException((Throwable) null);
        /*@ nullable */ String msg13 = e1.getMessage(); //@ check msg13 != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ConcurrentModificationException e0 = new ConcurrentModificationException("m", c);
        /*@ nullable */ String msg14 = e0.getMessage(); //@ check !msg14.equals("m");
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ConcurrentModificationException e1 = new ConcurrentModificationException((String) null, c);
        /*@ nullable */ String msg15 = e1.getMessage(); //@ check msg15 != null;
        //@ check e1.getCause() != c;
        ConcurrentModificationException e2 = new ConcurrentModificationException("m", (Throwable) null);
        /*@ nullable */ String msg16 = e2.getMessage(); //@ check !msg16.equals("m");
        //@ check e2.getCause() != null;
    }
}
