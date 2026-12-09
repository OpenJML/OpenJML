import java.io.*;

public class TestWriteAbortedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Exception();
        wrong_construct_String_Exception();
        System.out.println("DONE");
    }

    public static void construct_String_Exception() {
        Throwable c2 = new RuntimeException();
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        //@ check e0.getCause() == x0;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == x0;
        WriteAbortedException e1 = new WriteAbortedException(null, null);
        //@ check e1.getCause() == null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == null;
        ObjectStreamException s = e0;
    }

    public static void wrong_construct_String_Exception() {
        Throwable c2 = new RuntimeException();
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        //@ check e0.getCause() != x0;
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == x0);
        WriteAbortedException e1 = new WriteAbortedException(null, null);
        //@ check e1.getCause() != null;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == null);
        ObjectStreamException s = e0;
    }
}
