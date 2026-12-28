import java.util.*;

public class TestInvalidPropertiesFormatException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        construct_String();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((Throwable) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        java.io.IOException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((String) null);
        /*@ nullable */ String msg4 = e1.getMessage(); //@ check msg4 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check msg5 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((Throwable) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((Throwable) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_1() {
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        /*@ nullable */ String msg7 = e0.getMessage();
        //@ check !msg7.equals("m");
    }

    public static void wrong_construct_String_2() {
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((String) null);
        /*@ nullable */ String msg8 = e1.getMessage();
        //@ check msg8 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        InvalidPropertiesFormatException e0 = new InvalidPropertiesFormatException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException((String) null);
        //@ check e1.getCause() != null;
    }
}
