public class TestNullPointerException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        stackTrace();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_stackTrace_1();
        wrong_stackTrace_2();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        NullPointerException e1 = new NullPointerException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void stackTrace() {
        NullPointerException e0 = new NullPointerException("m");
        Throwable r = e0.fillInStackTrace();
        //@ check r == e0;
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4.equals("m");
    }

    public static void wrong_construct_noargs_1() {
        NullPointerException e0 = new NullPointerException();
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check msg5 != null;
    }

    public static void wrong_construct_noargs_2() {
        NullPointerException e0 = new NullPointerException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        NullPointerException e0 = new NullPointerException("m");
        /*@ nullable */ String msg6 = e0.getMessage();
        //@ check !msg6.equals("m");
    }

    public static void wrong_construct_String_2() {
        NullPointerException e0 = new NullPointerException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NullPointerException e1 = new NullPointerException((String) null);
        /*@ nullable */ String msg7 = e1.getMessage();
        //@ check msg7 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        NullPointerException e0 = new NullPointerException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        NullPointerException e1 = new NullPointerException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_stackTrace_1() {
        NullPointerException e0 = new NullPointerException("m");
        Throwable r = e0.fillInStackTrace();
        //@ check r != e0;
    }

    public static void wrong_stackTrace_2() {
        NullPointerException e0 = new NullPointerException("m");
        Throwable r = e0.fillInStackTrace();
        /*@ nullable */ String msg8 = e0.getMessage();
        //@ check !msg8.equals("m");
    }
}
