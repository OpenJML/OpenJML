import java.util.*;

public class TestIllegalFormatWidthException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_int();
        wrong_construct_int();
        System.out.println("DONE");
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        //@ check e0.getWidth() == -3;
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_int() {
        Throwable c2 = new RuntimeException();
        IllegalFormatWidthException e0 = new IllegalFormatWidthException(-3);
        //@ check !(e0.getWidth() == -3);
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        IllegalFormatException s = e0;
    }
}
