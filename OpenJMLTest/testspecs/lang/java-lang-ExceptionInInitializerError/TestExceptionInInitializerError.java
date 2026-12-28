public class TestExceptionInInitializerError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_Throwable();
        construct_String();
        getException();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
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
        wrong_getException_1();
        wrong_getException_2();
        wrong_getException_3();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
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
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2 == null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == null;
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((String) null);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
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

    public static void wrong_construct_noargs_1() {
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_noargs_2() {
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        /*@ nullable */ String msg7 = e0.getMessage();
        //@ check msg7 != null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        /*@ nullable */ String msg8 = e1.getMessage();
        //@ check msg8 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_1() {
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        /*@ nullable */ String msg9 = e0.getMessage();
        //@ check !msg9.equals("m");
    }

    public static void wrong_construct_String_2() {
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == null);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((String) null);
        /*@ nullable */ String msg10 = e1.getMessage();
        //@ check msg10 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_getException_1() {
        Throwable c = new RuntimeException();
        ExceptionInInitializerError e0 = new ExceptionInInitializerError(c);
        //@ check e0.getException() != c;
    }

    public static void wrong_getException_2() {
        ExceptionInInitializerError e1 = new ExceptionInInitializerError((Throwable) null);
        //@ check e1.getException() != null;
    }

    public static void wrong_getException_3() {
        ExceptionInInitializerError e2 = new ExceptionInInitializerError("m");
        //@ check e2.getException() != null;
    }
}
