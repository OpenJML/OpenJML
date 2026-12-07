import java.util.*;

public class TestIllegalFormatPrecisionException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        System.out.println("DONE");
    }

    public static void construct() {
        IllegalFormatPrecisionException e = new IllegalFormatPrecisionException(-3);
        //@ check e.getPrecision() == -3;
        //@ check e.getCause() == null;
        String m = e.getMessage();
        //@ check m != null;
        IllegalFormatException s = e;
    }
}
