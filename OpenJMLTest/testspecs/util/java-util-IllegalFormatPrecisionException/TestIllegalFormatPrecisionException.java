import java.util.*;

public class TestIllegalFormatPrecisionException {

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
        IllegalFormatPrecisionException e0 = new IllegalFormatPrecisionException(-3);
        //@ check e0.getPrecision() == -3;
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_int_1() {
        IllegalFormatPrecisionException e0 = new IllegalFormatPrecisionException(-3);
        //@ check !(e0.getPrecision() == -3);
    }

    public static void wrong_construct_int_2() {
        IllegalFormatPrecisionException e0 = new IllegalFormatPrecisionException(-3);
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_int_3() {
        IllegalFormatPrecisionException e0 = new IllegalFormatPrecisionException(-3);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_int_4() {
        Throwable c2 = new RuntimeException();
        IllegalFormatPrecisionException e0 = new IllegalFormatPrecisionException(-3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }
}
