import java.nio.file.*;
import java.io.IOException;

public class TestDirectoryIteratorException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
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

    public static void construct_IOException() {
        IOException c = new IOException("io");
        DirectoryIteratorException e = new DirectoryIteratorException(c);
        //@ check e.getCause() == c;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullCause() {
        boolean thrown = false;
        try { new DirectoryIteratorException((IOException) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void unwrap() {
        IOException c = new IOException("io");
        /*@ nullable */ IOException caught = null;
        try { throw new DirectoryIteratorException(c); } catch (DirectoryIteratorException e) { caught = e.getCause(); }
        //@ check caught == c;
    }

    public static void wrong_construct_IOException_1() {
        IOException c = new IOException("io");
        DirectoryIteratorException e = new DirectoryIteratorException(c);
        //@ check e.getCause() != c;
    }

    public static void wrong_construct_IOException_2() {
        IOException c = new IOException("io");
        DirectoryIteratorException e = new DirectoryIteratorException(c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_IOException_3() {
        IOException c = new IOException("io");
        DirectoryIteratorException e = new DirectoryIteratorException(c);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullCause() {
        boolean thrown = false;
        try { new DirectoryIteratorException((IOException) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_unwrap() {
        IOException c = new IOException("io");
        /*@ nullable */ IOException caught = null;
        try { throw new DirectoryIteratorException(c); } catch (DirectoryIteratorException e) { caught = e.getCause(); }
        //@ check caught != c;
    }
}
