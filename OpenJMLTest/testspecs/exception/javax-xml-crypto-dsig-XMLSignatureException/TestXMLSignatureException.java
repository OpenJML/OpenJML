import java.io.PrintStream;
import java.io.PrintWriter;
import javax.xml.crypto.dsig.*;

public class TestXMLSignatureException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        XMLSignatureException obj = new XMLSignatureException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 == null;
    }

    public static void construct_String(/*@ nullable */ String message) {
        XMLSignatureException obj = new XMLSignatureException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
        XMLSignatureException obj = new XMLSignatureException(message, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        XMLSignatureException obj = new XMLSignatureException(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (cause == null) == (msg0 == null);
    }

    public static void constant() {
        Exception obj = new XMLSignatureException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
