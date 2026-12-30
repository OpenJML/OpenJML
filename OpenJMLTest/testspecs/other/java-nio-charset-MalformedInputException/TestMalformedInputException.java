import java.nio.charset.*;

public class TestMalformedInputException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        negative();
        wrong_negative();
        System.out.println("DONE");
    }

    public static void construct() {
        MalformedInputException e = new MalformedInputException(3);
        //@ check e.getInputLength() == 3;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void negative() {
        MalformedInputException e = new MalformedInputException(-1);
        //@ check e.getInputLength() == -1;
    }

    public static void wrong_construct_1() {
        MalformedInputException e = new MalformedInputException(3);
        //@ check e.getInputLength() != 3;
    }

    public static void wrong_construct_2() {
        MalformedInputException e = new MalformedInputException(3);
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_3() {
        MalformedInputException e = new MalformedInputException(3);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_4() {
        MalformedInputException e = new MalformedInputException(3);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_negative() {
        MalformedInputException e = new MalformedInputException(-1);
        //@ check e.getInputLength() != -1;
    }
}
