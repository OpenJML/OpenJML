import java.util.*;

public class TestInvalidPropertiesFormatException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        construct_String();
        wrong_construct_Throwable();
        wrong_construct_String();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
        java.io.IOException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
        java.io.IOException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }
}
