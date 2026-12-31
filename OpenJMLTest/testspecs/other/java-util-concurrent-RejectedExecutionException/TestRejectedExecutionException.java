import java.util.concurrent.*;

public class TestRejectedExecutionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_String_Throwable();
        construct_Throwable();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RejectedExecutionException e1 = new RejectedExecutionException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RejectedExecutionException e1 = new RejectedExecutionException((String) null, c);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == c;
        RejectedExecutionException e2 = new RejectedExecutionException("m", (Throwable) null);
        /*@ nullable */ String msg2 = e2.getMessage();
        //@ check msg2.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        RejectedExecutionException e1 = new RejectedExecutionException((Throwable) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        RejectedExecutionException e0 = new RejectedExecutionException();
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 != null;
    }

    public static void wrong_construct_noargs_2() {
        RejectedExecutionException e0 = new RejectedExecutionException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check !(msg0.equals("m"));
    }

    public static void wrong_construct_String_2() {
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((String) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check !(msg0.equals("m"));
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((String) null, c);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e2 = new RejectedExecutionException("m", (Throwable) null);
        /*@ nullable */ String msg2 = e2.getMessage();
        //@ check !(msg2.equals("m"));
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e2 = new RejectedExecutionException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        /*@ nullable */ String msg0 = e0.getMessage();
        //@ check msg0 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((Throwable) null);
        /*@ nullable */ String msg1 = e1.getMessage();
        //@ check msg1 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        RejectedExecutionException e0 = new RejectedExecutionException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        RejectedExecutionException e1 = new RejectedExecutionException((Throwable) null);
        //@ check e1.getCause() != null;
    }
}
