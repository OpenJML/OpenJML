import java.util.*;

public class TestMissingResourceException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_String_String();
        wrong_construct_String_String_String();
        System.out.println("DONE");
    }

    public static void construct_String_String_String() {
        Throwable c2 = new RuntimeException();
        MissingResourceException e0 = new MissingResourceException("m", "C", "K");
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1.equals("m");
        //@ check e0.getClassName() == "C";
        //@ check e0.getKey() == "K";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        MissingResourceException e1 = new MissingResourceException(null, null, null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getClassName() == null;
        //@ check e1.getKey() == null;
        //@ check e1.getCause() == null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_String_String_String() {
        Throwable c2 = new RuntimeException();
        MissingResourceException e0 = new MissingResourceException("m", "C", "K");
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check !msg3.equals("m");
        //@ check e0.getClassName() != "C";
        //@ check e0.getKey() != "K";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        MissingResourceException e1 = new MissingResourceException(null, null, null);
        /*@ nullable */ String msg4 = e1.getMessage(); //@ check msg4 != null;
        //@ check e1.getClassName() != null;
        //@ check e1.getKey() != null;
        //@ check e1.getCause() != null;
        RuntimeException s = e0;
    }
}
