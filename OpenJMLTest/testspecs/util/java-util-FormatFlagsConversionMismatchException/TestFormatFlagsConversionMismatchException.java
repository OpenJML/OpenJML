import java.util.*;

public class TestFormatFlagsConversionMismatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_char();
        wrong_construct_String_char_1();
        wrong_construct_String_char_2();
        wrong_construct_String_char_3();
        wrong_construct_String_char_4();
        wrong_construct_String_char_5();
        wrong_construct_String_char_6();
        message();
        wrong_message();
        System.out.println("DONE");
    }

    public static void construct_String_char() {
        Throwable c2 = new RuntimeException();
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check e0.getFlags() == "f";
        //@ check e0.getConversion() == 'x';
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        thrown = false;
        try { new FormatFlagsConversionMismatchException((String) null, 'x'); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        IllegalFormatException s = e0;
    }

    public static void wrong_construct_String_char_1() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check e0.getFlags() != "f";
    }

    public static void wrong_construct_String_char_2() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check !(e0.getConversion() == 'x');
    }

    public static void wrong_construct_String_char_3() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_String_char_4() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_char_5() {
        Throwable c2 = new RuntimeException();
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_char_6() {
        Throwable c2 = new RuntimeException();
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'x');
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new FormatFlagsConversionMismatchException((String) null, 'x'); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void message() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'd');
        String msg = e0.getMessage();
        //@ check msg.equals("Conversion = d, Flags = f");
    }

    public static void wrong_message() {
        FormatFlagsConversionMismatchException e0 = new FormatFlagsConversionMismatchException("f", 'd');
        String msg = e0.getMessage();
        //@ check !msg.equals("Conversion = d, Flags = f");
    }
}
