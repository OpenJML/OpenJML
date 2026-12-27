public class TestVerifyError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        LinkageError s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        VerifyError e1 = new VerifyError((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        VerifyError e0 = new VerifyError();
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_noargs_2() {
        VerifyError e0 = new VerifyError();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        VerifyError e0 = new VerifyError("m");
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check !msg5.equals("m");
    }

    public static void wrong_construct_String_2() {
        VerifyError e0 = new VerifyError("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        VerifyError e1 = new VerifyError((String) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        VerifyError e0 = new VerifyError("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        VerifyError e1 = new VerifyError((String) null);
        //@ check e1.getCause() != null;
    }
}
