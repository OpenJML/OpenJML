import java.time.DateTimeException;

public class TestDateTimeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        withCause();
        System.out.println("DONE");
    }

    public static void construct() {
        DateTimeException e = new DateTimeException("bad date");
        //@ check e.getMessage() == "bad date";
        //@ check e.getCause() == null;
        RuntimeException r = e;
    }

    public static void withCause() {
        ArithmeticException c = new ArithmeticException();
        DateTimeException e = new DateTimeException("overflow", c);
        //@ check e.getMessage() == "overflow";
        //@ check e.getCause() == c;
        DateTimeException f = new DateTimeException("x", null);
        //@ check f.getCause() == null;
    }
}
