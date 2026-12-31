import java.io.PrintStream;
import java.io.PrintWriter;
import javax.xml.crypto.*;

public class TestURIReferenceException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        construct_String_Throwable_URIReference("m", new RuntimeException("c"), new javax.xml.crypto.URIReference() { public String getURI() { return "u"; } public String getType() { return "t"; } });
        construct_String_Throwable_URIReference(null, new RuntimeException("c"), new javax.xml.crypto.URIReference() { public String getURI() { return "u"; } public String getType() { return "t"; } });
        construct_String_Throwable_URIReference("m", null, new javax.xml.crypto.URIReference() { public String getURI() { return "u"; } public String getType() { return "t"; } });
        null_String_Throwable_URIReference("m", new RuntimeException("c"), new javax.xml.crypto.URIReference() { public String getURI() { return "u"; } public String getType() { return "t"; } });
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        URIReferenceException obj = new URIReferenceException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 == null;
        //@ check obj.getURIReference() == null;
    }

    public static void construct_String(/*@ nullable */ String message) {
        URIReferenceException obj = new URIReferenceException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getURIReference() == null;
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
        URIReferenceException obj = new URIReferenceException(message, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getURIReference() == null;
    }

    public static void construct_String_Throwable_URIReference(/*@ nullable */ String message, /*@ nullable */ Throwable cause, URIReference uriReference) {
        URIReferenceException obj = new URIReferenceException(message, cause, uriReference);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getURIReference() == uriReference;
    }

    public static void null_String_Throwable_URIReference(/*@ nullable */ String message, /*@ nullable */ Throwable cause, URIReference uriReference) {
        boolean thrown = false;
        try { new URIReferenceException(message, cause, (URIReference) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        URIReferenceException obj = new URIReferenceException(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getURIReference() == null;
    }

    public static void constant() {
        Exception obj = new URIReferenceException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
