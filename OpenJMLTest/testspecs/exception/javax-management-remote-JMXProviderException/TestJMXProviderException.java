import javax.management.remote.*;

public class TestJMXProviderException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        JMXProviderException obj = new JMXProviderException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 == null;
    }

    public static void construct_String(/*@ nullable */ String message) {
        JMXProviderException obj = new JMXProviderException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void construct_String_Throwable(/*@ nullable */ String message, /*@ nullable */ Throwable cause) {
        JMXProviderException obj = new JMXProviderException(message, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == cause;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void constant() {
        java.io.IOException obj = new JMXProviderException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
