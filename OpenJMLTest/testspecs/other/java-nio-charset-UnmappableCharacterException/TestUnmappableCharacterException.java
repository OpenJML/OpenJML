import java.nio.charset.*;

public class TestUnmappableCharacterException {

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
        UnmappableCharacterException e = new UnmappableCharacterException(3);
        //@ check e.getInputLength() == 3;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void negative() {
        UnmappableCharacterException e = new UnmappableCharacterException(-1);
        //@ check e.getInputLength() == -1;
    }

    public static void wrong_construct_1() {
        UnmappableCharacterException e = new UnmappableCharacterException(3);
        //@ check e.getInputLength() != 3;
    }

    public static void wrong_construct_2() {
        UnmappableCharacterException e = new UnmappableCharacterException(3);
        //@ check e.getCause() != null;
    }

    public static void wrong_construct_3() {
        UnmappableCharacterException e = new UnmappableCharacterException(3);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_construct_4() {
        UnmappableCharacterException e = new UnmappableCharacterException(3);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_negative() {
        UnmappableCharacterException e = new UnmappableCharacterException(-1);
        //@ check e.getInputLength() != -1;
    }
}
