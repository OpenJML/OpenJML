import java.util.*;

public class TestFormatFlagsConversionMismatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_char();
        wrong_construct_String_char();
        System.out.println("DONE");
    }

    public static void construct_String_char() {
        Throwable c2 = new RuntimeException();
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check e0.getFlags() == "f";
        //@ check e0.getConversion() == 'x';
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new FormatFlagsConversionMismatchException((String) null, 'x'); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_String_char() {
        Throwable c2 = new RuntimeException();
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check e0.getFlags() != "f";
        //@ check !(e0.getConversion() == 'x');
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        thrown = false;
        try { new FormatFlagsConversionMismatchException((String) null, 'x'); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        IllegalFormatException s = e0;
    }
}
