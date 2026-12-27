import java.io.*;

public class TestInterruptedIOException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        fields();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_fields_1();
        wrong_fields_2();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IOException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InterruptedIOException e1 = new InterruptedIOException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void fields() {
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.bytesTransferred == 0;
        InterruptedIOException e1 = new InterruptedIOException("m");
        //@ check e1.bytesTransferred == 0;
    }

    public static void wrong_construct_noargs_1() {
        InterruptedIOException e0 = new InterruptedIOException();
        /*@ nullable */ String msg4 = e0.getMessage();
        //@ check msg4 != null;
    }

    public static void wrong_construct_noargs_2() {
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        InterruptedIOException e0 = new InterruptedIOException("m");
        /*@ nullable */ String msg5 = e0.getMessage();
        //@ check !msg5.equals("m");
    }

    public static void wrong_construct_String_2() {
        InterruptedIOException e0 = new InterruptedIOException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InterruptedIOException e1 = new InterruptedIOException((String) null);
        /*@ nullable */ String msg6 = e1.getMessage();
        //@ check msg6 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        InterruptedIOException e1 = new InterruptedIOException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_fields_1() {
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.bytesTransferred != 0;
    }

    public static void wrong_fields_2() {
        InterruptedIOException e1 = new InterruptedIOException("m");
        //@ check e1.bytesTransferred != 0;
    }
}
