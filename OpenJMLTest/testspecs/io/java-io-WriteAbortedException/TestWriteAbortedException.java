import java.io.*;

public class TestWriteAbortedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Exception();
        wrong_construct_String_Exception_1();
        wrong_construct_String_Exception_2();
        wrong_construct_String_Exception_3();
        wrong_construct_String_Exception_4();
        detail("s", new IOException());
        wrong_message(new WriteAbortedException("s", new IOException()));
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

    public static void wrong_construct_String_Exception_1() {
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        //@ check e0.getCause() != x0;
    }

    public static void wrong_construct_String_Exception_2() {
        Throwable c2 = new RuntimeException();
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == x0);
    }

    public static void wrong_construct_String_Exception_3() {
        Throwable c2 = new RuntimeException();
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        WriteAbortedException e1 = new WriteAbortedException(null, null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Exception_4() {
        Throwable c2 = new RuntimeException();
        Exception x0 = new Exception();
        WriteAbortedException e0 = new WriteAbortedException("m", x0);
        boolean thrown;
        thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        WriteAbortedException e1 = new WriteAbortedException(null, null);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == null);
    }

    public static void detail(String s, Exception x) {
        WriteAbortedException e = new WriteAbortedException(s, x);
        /*@ nullable */ Throwable c = e.getCause();
        //@ check c == x & e.detail == x;
    }

    public static void wrong_message(WriteAbortedException e) {
        /*@ nullable */ String m = e.getMessage();
        //@ check m == null;
    }
}
