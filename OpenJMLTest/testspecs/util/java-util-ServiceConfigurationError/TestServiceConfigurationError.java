import java.util.*;

public class TestServiceConfigurationError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String();
        construct_String_Throwable();
        wrong_construct_String();
        wrong_construct_String_Throwable();
        System.out.println("DONE");
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ServiceConfigurationError e0 = new ServiceConfigurationError("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        ServiceConfigurationError e1 = new ServiceConfigurationError((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
        Error s = e0;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServiceConfigurationError e0 = new ServiceConfigurationError("m", c);
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ServiceConfigurationError e1 = new ServiceConfigurationError((String) null, c);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == c;
        ServiceConfigurationError e2 = new ServiceConfigurationError("m", (Throwable) null);
        //@ check e2.getMessage() == "m";
        //@ check e2.getCause() == null;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        ServiceConfigurationError e0 = new ServiceConfigurationError("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        ServiceConfigurationError e1 = new ServiceConfigurationError((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
        Error s = e0;
    }

    public static void wrong_construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ServiceConfigurationError e0 = new ServiceConfigurationError("m", c);
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ServiceConfigurationError e1 = new ServiceConfigurationError((String) null, c);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != c;
        ServiceConfigurationError e2 = new ServiceConfigurationError("m", (Throwable) null);
        //@ check e2.getMessage() != "m";
        //@ check e2.getCause() != null;
    }
}
