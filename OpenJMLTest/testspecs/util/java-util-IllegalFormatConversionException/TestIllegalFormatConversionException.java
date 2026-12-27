import java.util.*;

public class TestIllegalFormatConversionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_char_Class();
        wrong_construct_char_Class();
        System.out.println("DONE");
    }

    public static void construct_char_Class() {
        Throwable c2 = new RuntimeException();
        Class<?> k = String.class;
        IllegalFormatConversionException e0 = new IllegalFormatConversionException('x', k);
        //@ check e0.getConversion() == 'x';
        //@ check e0.getArgumentClass() == k;
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new IllegalFormatConversionException('x', (Class<?>) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_char_Class() {
        Throwable c2 = new RuntimeException();
        Class<?> k = String.class;
        IllegalFormatConversionException e0 = new IllegalFormatConversionException('x', k);
        //@ check !(e0.getConversion() == 'x');
        //@ check e0.getArgumentClass() != k;
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2 == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        thrown = false;
        try { new IllegalFormatConversionException('x', (Class<?>) null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        IllegalFormatException s = e0;
    }
}
