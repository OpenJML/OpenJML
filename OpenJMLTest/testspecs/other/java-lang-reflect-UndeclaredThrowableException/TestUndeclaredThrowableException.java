import java.lang.reflect.*;

public class TestUndeclaredThrowableException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Throwable();
        construct_Throwable_String();
        getUndeclaredThrowable();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        wrong_construct_Throwable_String_1();
        wrong_construct_Throwable_String_2();
        wrong_construct_Throwable_String_3();
        wrong_construct_Throwable_String_4();
        wrong_construct_Throwable_String_5();
        wrong_construct_Throwable_String_6();
        wrong_construct_Throwable_String_7();
        wrong_getUndeclaredThrowable_1();
        wrong_getUndeclaredThrowable_2();
        wrong_getUndeclaredThrowable_3();
        System.out.println("DONE");
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null);
        /*@ nullable */ String msg2 = e1.getMessage(); //@ check msg2 == null;
        //@ check e1.getCause() == null;
        RuntimeException s = e0;
    }

    public static void construct_Throwable_String() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null, "m");
        /*@ nullable */ String msg4 = e1.getMessage(); //@ check msg4.equals("m");
        //@ check e1.getCause() == null;
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(c, (String) null);
        /*@ nullable */ String msg5 = e2.getMessage(); //@ check msg5 == null;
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

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null);
        /*@ nullable */ String msg7 = e1.getMessage();
        //@ check msg7 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_Throwable_String_1() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        /*@ nullable */ String msg8 = e0.getMessage();
        //@ check !msg8.equals("m");
    }

    public static void wrong_construct_Throwable_String_2() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_String_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_String_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null, "m");
        /*@ nullable */ String msg9 = e1.getMessage();
        //@ check !msg9.equals("m");
    }

    public static void wrong_construct_Throwable_String_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e1 = new UndeclaredThrowableException((Throwable) null, "m");
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_Throwable_String_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(c, (String) null);
        /*@ nullable */ String msg10 = e2.getMessage();
        //@ check msg10 != null;
    }

    public static void wrong_construct_Throwable_String_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c, "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(c, (String) null);
        //@ check e2.getCause() != c;
    }

    public static void wrong_getUndeclaredThrowable_1() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e0 = new UndeclaredThrowableException(c);
        //@ check e0.getUndeclaredThrowable() != c;
    }

    public static void wrong_getUndeclaredThrowable_2() {
        Throwable c = new RuntimeException();
        UndeclaredThrowableException e1 = new UndeclaredThrowableException(c, "m");
        //@ check e1.getUndeclaredThrowable() != c;
    }

    public static void wrong_getUndeclaredThrowable_3() {
        UndeclaredThrowableException e2 = new UndeclaredThrowableException(null);
        //@ check e2.getUndeclaredThrowable() != null;
    }
}
