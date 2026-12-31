import java.awt.print.*;
import java.io.IOException;

public class TestPrinterIOException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_IOException(new java.io.IOException("c"));
        construct_IOException(null);
        System.out.println("DONE");
    }

    public static void construct_IOException(/*@ nullable */ IOException exception) {
        PrinterIOException obj = new PrinterIOException(exception);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == exception;
        //@ check obj.getIOException() == exception;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == exception;
    }
}
