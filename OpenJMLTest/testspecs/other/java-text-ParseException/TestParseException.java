import java.text.*;

public class TestParseException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        nullMessage();
        wrong_nullMessage_1();
        wrong_nullMessage_2();
        System.out.println("DONE");
    }

    public static void construct() {
        ParseException e = new ParseException("m", 4);
        //@ check e.getErrorOffset() == 4;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg.equals("m");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void nullMessage() {
        ParseException e = new ParseException(null, -1);
        //@ check e.getErrorOffset() == -1;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_1() {
        ParseException e = new ParseException("m", 4);
        //@ check e.getErrorOffset() != 4;
    }

    public static void wrong_construct_2() {
        ParseException e = new ParseException("m", 4);
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_3() {
        ParseException e = new ParseException("m", 4);
        /*@ nullable */ String msg = e.getMessage();
        //@ check !(msg.equals("m"));
    }

    public static void wrong_construct_4() {
        ParseException e = new ParseException("m", 4);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_nullMessage_1() {
        ParseException e = new ParseException(null, -1);
        //@ check e.getErrorOffset() != -1;
    }

    public static void wrong_nullMessage_2() {
        ParseException e = new ParseException(null, -1);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
    }
}
