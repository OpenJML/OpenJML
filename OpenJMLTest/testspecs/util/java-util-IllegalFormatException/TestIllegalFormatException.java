import java.util.*;

public class TestIllegalFormatException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        stringValued();
        intValued();
        charValued();
        nullArguments();
        others();
        wrong_stringValued_1();
        wrong_stringValued_2();
        wrong_stringValued_3();
        wrong_stringValued_4();
        wrong_stringValued_5();
        wrong_stringValued_6();
        wrong_stringValued_7();
        wrong_stringValued_8();
        wrong_intValued_1();
        wrong_intValued_2();
        wrong_intValued_3();
        wrong_intValued_4();
        wrong_charValued_1();
        wrong_charValued_2();
        wrong_charValued_3();
        wrong_charValued_4();
        wrong_others_1();
        wrong_others_2();
        wrong_others_3();
        wrong_others_4();
        wrong_others_5();
        wrong_others_6();
        wrong_others_7();
        wrong_others_8();
        wrong_others_9();
        wrong_others_10();
        System.out.println("DONE");
    }

    public static void stringValued() {
        String f = "-#";
        DuplicateFormatFlagsException e1 = new DuplicateFormatFlagsException(f);
        //@ check e1.getFlags() == f;
        //@ check e1.getCause() == null;
        IllegalFormatFlagsException e2 = new IllegalFormatFlagsException(f);
        //@ check e2.getFlags() == f;
        UnknownFormatFlagsException e3 = new UnknownFormatFlagsException(f);
        //@ check e3.getFlags() == f;
        MissingFormatArgumentException e4 = new MissingFormatArgumentException(f);
        //@ check e4.getFormatSpecifier() == f;
        MissingFormatWidthException e5 = new MissingFormatWidthException(f);
        //@ check e5.getFormatSpecifier() == f;
        UnknownFormatConversionException e6 = new UnknownFormatConversionException(f);
        //@ check e6.getConversion() == f;
        String m = e6.getMessage();
        //@ check m != null;
        IllegalArgumentException ia = e1;
    }

    public static void intValued() {
        IllegalFormatCodePointException e1 = new IllegalFormatCodePointException(0x110000);
        //@ check e1.getCodePoint() == 0x110000;
        IllegalFormatPrecisionException e2 = new IllegalFormatPrecisionException(-3);
        //@ check e2.getPrecision() == -3;
        IllegalFormatWidthException e3 = new IllegalFormatWidthException(7);
        //@ check e3.getWidth() == 7;
        String m = e3.getMessage();
        //@ check m != null;
    }

    public static void charValued() {
        FormatFlagsConversionMismatchException e1 = new FormatFlagsConversionMismatchException("#", 'd');
        //@ check e1.getConversion() == 'd';
        //@ check e1.getFlags().equals("#");
        IllegalFormatConversionException e2 = new IllegalFormatConversionException('d', String.class);
        //@ check e2.getConversion() == 'd';
        //@ check e2.getArgumentClass() == String.class;
    }

    public static void nullArguments() {
        try {
            new DuplicateFormatFlagsException(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            new FormatFlagsConversionMismatchException(null, 'x');
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            new IllegalFormatConversionException('x', null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            new MissingFormatArgumentException(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void others() {
        IllformedLocaleException e1 = new IllformedLocaleException("bad", 3);
        //@ check e1.getErrorIndex() == 3;
        IllformedLocaleException e2 = new IllformedLocaleException("bad");
        //@ check e2.getErrorIndex() == -1;
        /*@ nullable */ String msg1 = e2.getMessage(); //@ check msg1.equals("bad");
        IllformedLocaleException e3 = new IllformedLocaleException();
        //@ check e3.getErrorIndex() == -1;
        /*@ nullable */ String msg2 = e3.getMessage(); //@ check msg2 == null;
        InputMismatchException e4 = new InputMismatchException("x");
        /*@ nullable */ String msg3 = e4.getMessage(); //@ check msg3.equals("x");
        NoSuchElementException ns = e4;
        FormatterClosedException e5 = new FormatterClosedException();
        /*@ nullable */ String msg4 = e5.getMessage(); //@ check msg4 == null;
        InvalidPropertiesFormatException e6 = new InvalidPropertiesFormatException("p");
        /*@ nullable */ String msg5 = e6.getMessage(); //@ check msg5.equals("p");
        RuntimeException r = new RuntimeException();
        ServiceConfigurationError e7 = new ServiceConfigurationError("s", r);
        /*@ nullable */ String msg6 = e7.getMessage(); //@ check msg6.equals("s");
        //@ check e7.getCause() == r;
    }

    public static void wrong_stringValued_1() {
        String f = "-#";
        DuplicateFormatFlagsException e1 = new DuplicateFormatFlagsException(f);
        //@ check e1.getFlags() != f;
    }

    public static void wrong_stringValued_2() {
        String f = "-#";
        DuplicateFormatFlagsException e1 = new DuplicateFormatFlagsException(f);
        //@ check e1.getCause() != null;
    }

    public static void wrong_stringValued_3() {
        String f = "-#";
        IllegalFormatFlagsException e2 = new IllegalFormatFlagsException(f);
        //@ check e2.getFlags() != f;
    }

    public static void wrong_stringValued_4() {
        String f = "-#";
        UnknownFormatFlagsException e3 = new UnknownFormatFlagsException(f);
        //@ check e3.getFlags() != f;
    }

    public static void wrong_stringValued_5() {
        String f = "-#";
        MissingFormatArgumentException e4 = new MissingFormatArgumentException(f);
        //@ check e4.getFormatSpecifier() != f;
    }

    public static void wrong_stringValued_6() {
        String f = "-#";
        MissingFormatWidthException e5 = new MissingFormatWidthException(f);
        //@ check e5.getFormatSpecifier() != f;
    }

    public static void wrong_stringValued_7() {
        String f = "-#";
        UnknownFormatConversionException e6 = new UnknownFormatConversionException(f);
        //@ check e6.getConversion() != f;
    }

    public static void wrong_stringValued_8() {
        String f = "-#";
        UnknownFormatConversionException e6 = new UnknownFormatConversionException(f);
        String m = e6.getMessage();
        //@ check m == null;
    }

    public static void wrong_intValued_1() {
        IllegalFormatCodePointException e1 = new IllegalFormatCodePointException(0x110000);
        //@ check e1.getCodePoint() != 0x110000;
    }

    public static void wrong_intValued_2() {
        IllegalFormatPrecisionException e2 = new IllegalFormatPrecisionException(-3);
        //@ check !(e2.getPrecision() == -3);
    }

    public static void wrong_intValued_3() {
        IllegalFormatWidthException e3 = new IllegalFormatWidthException(7);
        //@ check e3.getWidth() != 7;
    }

    public static void wrong_intValued_4() {
        IllegalFormatWidthException e3 = new IllegalFormatWidthException(7);
        String m = e3.getMessage();
        //@ check m == null;
    }

    public static void wrong_charValued_1() {
        FormatFlagsConversionMismatchException e1 = new FormatFlagsConversionMismatchException("#", 'd');
        //@ check !(e1.getConversion() == 'd');
    }

    public static void wrong_charValued_2() {
        FormatFlagsConversionMismatchException e1 = new FormatFlagsConversionMismatchException("#", 'd');
        //@ check !(e1.getFlags().equals("#"));
    }

    public static void wrong_charValued_3() {
        IllegalFormatConversionException e2 = new IllegalFormatConversionException('d', String.class);
        //@ check !(e2.getConversion() == 'd');
    }

    public static void wrong_charValued_4() {
        IllegalFormatConversionException e2 = new IllegalFormatConversionException('d', String.class);
        //@ check e2.getArgumentClass() != String.class;
    }

    public static void wrong_others_1() {
        IllformedLocaleException e1 = new IllformedLocaleException("bad", 3);
        //@ check e1.getErrorIndex() != 3;
    }

    public static void wrong_others_2() {
        IllformedLocaleException e2 = new IllformedLocaleException("bad");
        //@ check !(e2.getErrorIndex() == -1);
    }

    public static void wrong_others_3() {
        IllformedLocaleException e2 = new IllformedLocaleException("bad");
        /*@ nullable */ String msg7 = e2.getMessage();
        //@ check !msg7.equals("bad");
    }

    public static void wrong_others_4() {
        IllformedLocaleException e3 = new IllformedLocaleException();
        //@ check !(e3.getErrorIndex() == -1);
    }

    public static void wrong_others_5() {
        IllformedLocaleException e3 = new IllformedLocaleException();
        /*@ nullable */ String msg8 = e3.getMessage();
        //@ check msg8 != null;
    }

    public static void wrong_others_6() {
        InputMismatchException e4 = new InputMismatchException("x");
        /*@ nullable */ String msg9 = e4.getMessage();
        //@ check !msg9.equals("x");
    }

    public static void wrong_others_7() {
        FormatterClosedException e5 = new FormatterClosedException();
        /*@ nullable */ String msg10 = e5.getMessage();
        //@ check msg10 != null;
    }

    public static void wrong_others_8() {
        InvalidPropertiesFormatException e6 = new InvalidPropertiesFormatException("p");
        /*@ nullable */ String msg11 = e6.getMessage();
        //@ check !msg11.equals("p");
    }

    public static void wrong_others_9() {
        RuntimeException r = new RuntimeException();
        ServiceConfigurationError e7 = new ServiceConfigurationError("s", r);
        /*@ nullable */ String msg12 = e7.getMessage();
        //@ check !msg12.equals("s");
    }

    public static void wrong_others_10() {
        RuntimeException r = new RuntimeException();
        ServiceConfigurationError e7 = new ServiceConfigurationError("s", r);
        //@ check e7.getCause() != r;
    }
}
