import java.util.*;

public class TestIllegalFormatWidthException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_int();
        wrong_construct_int_1();
        wrong_construct_int_2();
        wrong_construct_int_3();
        wrong_construct_int_4();
        System.out.println("DONE");
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        //@ check e0.getWidth() == -3;
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_int_1() {
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        //@ check !(e0.getWidth() == -3);
    }

    public static void wrong_construct_int_2() {
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_int_3() {
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_int_4() {
        Throwable c2 = new RuntimeException();
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
