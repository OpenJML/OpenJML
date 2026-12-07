import java.util.*;

public class TestIllegalFormatCodePointException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        System.out.println("DONE");
    }

    public static void construct() {
        IllegalFormatCodePointException e = new IllegalFormatCodePointException(0x110000);
        //@ check e.getCodePoint() == 0x110000;
        //@ check e.getCause() == null;
        String m = e.getMessage();
        //@ check m != null;
        IllegalFormatException s = e;
    }
}
