import java.util.*;

public class TestIllegalFormatException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        stringValued();
        intValued();
        charValued();
        nullArguments();
        others();
        wrong_stringValued();
        wrong_intValued();
        wrong_charValued();
        wrong_others();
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
        //@ check e2.getMessage() == "bad";
        IllformedLocaleException e3 = new IllformedLocaleException();
        //@ check e3.getErrorIndex() == -1;
        //@ check e3.getMessage() == null;
        InputMismatchException e4 = new InputMismatchException("x");
        //@ check e4.getMessage() == "x";
        NoSuchElementException ns = e4;
        FormatterClosedException e5 = new FormatterClosedException();
        //@ check e5.getMessage() == null;
        InvalidPropertiesFormatException e6 = new InvalidPropertiesFormatException("p");
        //@ check e6.getMessage() == "p";
        RuntimeException r = new RuntimeException();
        ServiceConfigurationError e7 = new ServiceConfigurationError("s", r);
        //@ check e7.getMessage() == "s";
        //@ check e7.getCause() == r;
    }

    public static void wrong_stringValued() {
        String f = "-#";
        DuplicateFormatFlagsException e1 = new DuplicateFormatFlagsException(f);
        //@ check e1.getFlags() != f;
        //@ check e1.getCause() != null;
        IllegalFormatFlagsException e2 = new IllegalFormatFlagsException(f);
        //@ check e2.getFlags() != f;
        UnknownFormatFlagsException e3 = new UnknownFormatFlagsException(f);
        //@ check e3.getFlags() != f;
        MissingFormatArgumentException e4 = new MissingFormatArgumentException(f);
        //@ check e4.getFormatSpecifier() != f;
        MissingFormatWidthException e5 = new MissingFormatWidthException(f);
        //@ check e5.getFormatSpecifier() != f;
        UnknownFormatConversionException e6 = new UnknownFormatConversionException(f);
        //@ check e6.getConversion() != f;
        String m = e6.getMessage();
        //@ check m == null;
        IllegalArgumentException ia = e1;
    }

    public static void wrong_intValued() {
        IllegalFormatCodePointException e1 = new IllegalFormatCodePointException(0x110000);
        //@ check e1.getCodePoint() != 0x110000;
        IllegalFormatPrecisionException e2 = new IllegalFormatPrecisionException(-3);
        //@ check !(e2.getPrecision() == -3);
        IllegalFormatWidthException e3 = new IllegalFormatWidthException(7);
        //@ check e3.getWidth() != 7;
        String m = e3.getMessage();
        //@ check m == null;
    }

    public static void wrong_charValued() {
        FormatFlagsConversionMismatchException e1 = new FormatFlagsConversionMismatchException("#", 'd');
        //@ check !(e1.getConversion() == 'd');
        //@ check !(e1.getFlags().equals("#"));
        IllegalFormatConversionException e2 = new IllegalFormatConversionException('d', String.class);
        //@ check !(e2.getConversion() == 'd');
        //@ check e2.getArgumentClass() != String.class;
    }

    public static void wrong_others() {
        IllformedLocaleException e1 = new IllformedLocaleException("bad", 3);
        //@ check e1.getErrorIndex() != 3;
        IllformedLocaleException e2 = new IllformedLocaleException("bad");
        //@ check !(e2.getErrorIndex() == -1);
        //@ check e2.getMessage() != "bad";
        IllformedLocaleException e3 = new IllformedLocaleException();
        //@ check !(e3.getErrorIndex() == -1);
        //@ check e3.getMessage() != null;
        InputMismatchException e4 = new InputMismatchException("x");
        //@ check e4.getMessage() != "x";
        NoSuchElementException ns = e4;
        FormatterClosedException e5 = new FormatterClosedException();
        //@ check e5.getMessage() != null;
        InvalidPropertiesFormatException e6 = new InvalidPropertiesFormatException("p");
        //@ check e6.getMessage() != "p";
        RuntimeException r = new RuntimeException();
        ServiceConfigurationError e7 = new ServiceConfigurationError("s", r);
        //@ check e7.getMessage() != "s";
        //@ check e7.getCause() != r;
    }
}
