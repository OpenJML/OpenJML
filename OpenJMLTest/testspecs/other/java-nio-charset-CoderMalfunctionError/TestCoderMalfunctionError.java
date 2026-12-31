import java.nio.charset.*;

public class TestCoderMalfunctionError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        nullCause();
        wrong_nullCause_1();
        wrong_nullCause_2();
        System.out.println("DONE");
    }

    public static void construct() {
        Exception c = new Exception("x");
        CoderMalfunctionError e = new CoderMalfunctionError(c);
        //@ check e.getCause() == c;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullCause() {
        CoderMalfunctionError e = new CoderMalfunctionError(null);
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_1() {
        Exception c = new Exception("x");
        CoderMalfunctionError e = new CoderMalfunctionError(c);
        //@ check e.getCause() != c;
    }

    public static void wrong_construct_2() {
        Exception c = new Exception("x");
        CoderMalfunctionError e = new CoderMalfunctionError(c);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_3() {
        Exception c = new Exception("x");
        CoderMalfunctionError e = new CoderMalfunctionError(c);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullCause_1() {
        CoderMalfunctionError e = new CoderMalfunctionError(null);
        //@ check e.getCause() != null;
    }

    public static void wrong_nullCause_2() {
        CoderMalfunctionError e = new CoderMalfunctionError(null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }
}
