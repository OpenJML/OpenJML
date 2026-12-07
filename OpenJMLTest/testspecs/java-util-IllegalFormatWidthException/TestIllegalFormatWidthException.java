import java.util.*;

public class TestIllegalFormatWidthException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        System.out.println("DONE");
    }

    public static void construct() {
        IllegalFormatWidthException e = new IllegalFormatWidthException(7);
        //@ check e.getWidth() == 7;
        //@ check e.getCause() == null;
        String m = e.getMessage();
        //@ check m != null;
        IllegalFormatException s = e;
    }
}
