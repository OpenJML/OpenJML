import java.io.*;

public class TestInterruptedIOException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        fields();
        wrong_construct_noargs();
        wrong_construct_String();
        wrong_fields();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IOException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        //@ check e0.getMessage() == "m";
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        InterruptedIOException e1 = new InterruptedIOException((String) null);
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() == null;
    }

    public static void fields() {
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.bytesTransferred == 0;
        InterruptedIOException e1 = new InterruptedIOException("m");
        //@ check e1.bytesTransferred == 0;
    }

    public static void wrong_construct_noargs() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IOException s = e0;
    }

    public static void wrong_construct_String() {
        Throwable c2 = new RuntimeException();
        InterruptedIOException e0 = new InterruptedIOException("m");
        //@ check e0.getMessage() != "m";
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        InterruptedIOException e1 = new InterruptedIOException((String) null);
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() != null;
    }

    public static void wrong_fields() {
        InterruptedIOException e0 = new InterruptedIOException();
        //@ check e0.bytesTransferred != 0;
        InterruptedIOException e1 = new InterruptedIOException("m");
        //@ check e1.bytesTransferred != 0;
    }
}
