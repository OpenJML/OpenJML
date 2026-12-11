public class TestExceptionInInitializerError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_Throwable();
        construct_String();
        getException();
        wrong_construct_noargs();
        wrong_construct_Throwable();
        wrong_construct_String();
        wrong_getException();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        LinkageError s = e0;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void getException() {
        Throwable c = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getException() == c;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getException() == null;
        ExceptionInInitializerError e2 = new ExceptionInInitializerError("m");
        //@ check e2.getException() == null;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
        LinkageError s = e0;
    }

    public static void wrong_construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_getException() {
        Throwable c = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getException() != c;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getException() != null;
        ExceptionInInitializerError e2 = new ExceptionInInitializerError("m");
        //@ check e2.getException() != null;
    }
}
