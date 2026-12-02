import java.util.*;

public class TestFormatFlagsConversionMismatchException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        nullArgument();
        System.out.println("DONE");
    }

    public static void construct() {
        String f = "#";
        FormatFlagsConversionMismatchException e = new FormatFlagsConversionMismatchException(f, 'd');
        //@ check e.getFlags() == f;
        //@ check e.getConversion() == 'd';
        //@ check e.getCause() == null;
        String m = e.getMessage();
        //@ check m != null;
        IllegalFormatException s = e;
    }

    public static void nullArgument() {
        try {
            new FormatFlagsConversionMismatchException(null, 'x');
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
