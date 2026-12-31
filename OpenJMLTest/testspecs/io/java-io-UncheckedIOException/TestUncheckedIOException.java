import java.io.*;

public class TestUncheckedIOException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_IOException();
        wrong_construct_String_IOException_1();
        wrong_construct_String_IOException_2();
        wrong_construct_String_IOException_3();
        nullMessage();
        wrong_nullMessage_1();
        wrong_nullMessage_2();
        nullCause2();
        wrong_nullCause2();
        construct_IOException();
        wrong_construct_IOException_1();
        wrong_construct_IOException_2();
        wrong_construct_IOException_3();
        nullCause();
        wrong_nullCause();
        unwrap();
        wrong_unwrap();
        System.out.println("DONE");
    }

    public static void construct_String_IOException() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException("m", c);
        //@ check e.getCause() == c;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("m");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullMessage() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(null, c);
        //@ check e.getCause() == c;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void nullCause2() {
        boolean thrown = false;
        try { new UncheckedIOException("m", null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void construct_IOException() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(c);
        //@ check e.getCause() == c;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullCause() {
        boolean thrown = false;
        try { new UncheckedIOException((IOException) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void unwrap() {
        IOException c = new IOException("io");
        /*@ nullable */ IOException caught = null;
        try { throw new UncheckedIOException(c); } catch (UncheckedIOException e) { caught = e.getCause(); }
        //@ check caught == c;
    }

    public static void wrong_construct_String_IOException_1() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException("m", c);
        //@ check e.getCause() != c;
    }

    public static void wrong_construct_String_IOException_2() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException("m", c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("m"));
    }

    public static void wrong_construct_String_IOException_3() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException("m", c);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullMessage_1() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(null, c);
        //@ check e.getCause() != c;
    }

    public static void wrong_nullMessage_2() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(null, c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }

    public static void wrong_nullCause2() {
        boolean thrown = false;
        try { new UncheckedIOException("m", null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_construct_IOException_1() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(c);
        //@ check e.getCause() != c;
    }

    public static void wrong_construct_IOException_2() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_IOException_3() {
        IOException c = new IOException("io");
        UncheckedIOException e = new UncheckedIOException(c);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullCause() {
        boolean thrown = false;
        try { new UncheckedIOException((IOException) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_unwrap() {
        IOException c = new IOException("io");
        /*@ nullable */ IOException caught = null;
        try { throw new UncheckedIOException(c); } catch (UncheckedIOException e) { caught = e.getCause(); }
        //@ check caught != c;
    }
}
