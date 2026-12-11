import java.lang.reflect.*;

public class TestUndeclaredThrowableException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        construct_Throwable_String();
        getUndeclaredThrowable();
        wrong_construct_Throwable();
        wrong_construct_Throwable_String();
        wrong_getUndeclaredThrowable();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
        RuntimeException s = e0;
    }

    public static void construct_Throwable_String() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null, "m");
        //@ check e1.getMessage() == "m";
        //@ check e1.getCause() == null;
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(c, (String) null);
        //@ check e2.getMessage() == null;
        //@ check e2.getCause() == c;
    }

    public static void getUndeclaredThrowable() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getUndeclaredThrowable() == c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException(c, "m");
        //@ check e1.getUndeclaredThrowable() == c;
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(null);
        //@ check e2.getUndeclaredThrowable() == null;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
        RuntimeException s = e0;
    }

    public static void wrong_construct_Throwable_String() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null, "m");
        //@ check e1.getMessage() != "m";
        //@ check e1.getCause() != null;
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(c, (String) null);
        //@ check e2.getMessage() != null;
        //@ check e2.getCause() != c;
    }

    public static void wrong_getUndeclaredThrowable() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getUndeclaredThrowable() != c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException(c, "m");
        //@ check e1.getUndeclaredThrowable() != c;
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(null);
        //@ check e2.getUndeclaredThrowable() != null;
    }
}
