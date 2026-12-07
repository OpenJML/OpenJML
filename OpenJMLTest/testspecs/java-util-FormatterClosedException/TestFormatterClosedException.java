import java.util.*;

public class TestFormatterClosedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        System.out.println("DONE");
    }

    public static void construct() {
        FormatterClosedException e = new FormatterClosedException();
        //@ check e.getMessage() == null;
        //@ check e.getCause() == null;
        IllegalStateException is = e;
    }
}
