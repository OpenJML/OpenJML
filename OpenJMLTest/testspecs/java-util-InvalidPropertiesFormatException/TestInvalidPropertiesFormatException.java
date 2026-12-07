import java.util.*;

public class TestInvalidPropertiesFormatException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        System.out.println("DONE");
    }

    public static void construct() {
        InvalidPropertiesFormatException e1 = new InvalidPropertiesFormatException("p");
        //@ check e1.getMessage() == "p";
        //@ check e1.getCause() == null;
        RuntimeException r = new RuntimeException();
        InvalidPropertiesFormatException e2 = new InvalidPropertiesFormatException(r);
        //@ check e2.getCause() == r;
        java.io.IOException io = e2;
    }
}
