import java.nio.charset.*;

public class TestUnsupportedCharsetException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        nullName();
        wrong_nullName_1();
        wrong_nullName_2();
        System.out.println("DONE");
    }

    public static void construct() {
        UnsupportedCharsetException e = new UnsupportedCharsetException("n");
        //@ check e.getCharsetName() == "n";
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("n");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void nullName() {
        UnsupportedCharsetException e = new UnsupportedCharsetException(null);
        //@ check e.getCharsetName() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("null");
    }

    public static void wrong_construct_1() {
        UnsupportedCharsetException e = new UnsupportedCharsetException("n");
        //@ check e.getCharsetName() != "n";
    }

    public static void wrong_construct_2() {
        UnsupportedCharsetException e = new UnsupportedCharsetException("n");
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_3() {
        UnsupportedCharsetException e = new UnsupportedCharsetException("n");
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("n"));
    }

    public static void wrong_construct_4() {
        UnsupportedCharsetException e = new UnsupportedCharsetException("n");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_nullName_1() {
        UnsupportedCharsetException e = new UnsupportedCharsetException(null);
        //@ check e.getCharsetName() != null;
    }

    public static void wrong_nullName_2() {
        UnsupportedCharsetException e = new UnsupportedCharsetException(null);
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("null"));
    }
}
