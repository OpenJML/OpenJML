import javax.xml.stream.*;

public class TestFactoryConfigurationError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        construct_Exception_String(new Exception("c"), "m");
        construct_Exception_String(null, "m");
        construct_Exception_String(new Exception("c"), null);
        construct_String_Exception("m", new Exception("c"));
        construct_String_Exception(null, new Exception("c"));
        construct_String_Exception("m", null);
        construct_String("m");
        construct_String(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        FactoryConfigurationError obj = new FactoryConfigurationError();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check obj.getException() == null;
        //@ check msg0 == null;
    }

    public static void construct_Exception(/*@ nullable */ Exception e) {
        FactoryConfigurationError obj = new FactoryConfigurationError(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getException() == e;
        //@ check (msg0 != null) == (e != null);
    }

    public static void construct_Exception_String(/*@ nullable */ Exception e, /*@ nullable */ String msg) {
        FactoryConfigurationError obj = new FactoryConfigurationError(e, msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getException() == e;
        //@ check (msg != null | e == null) ==> ((msg == null ? msg0 == null : msg.equals(msg0)));
        //@ check e != null ==> msg0 != null;
    }

    public static void construct_String_Exception(/*@ nullable */ String msg, /*@ nullable */ Exception e) {
        FactoryConfigurationError obj = new FactoryConfigurationError(msg, e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getException() == e;
        //@ check (msg != null | e == null) ==> ((msg == null ? msg0 == null : msg.equals(msg0)));
        //@ check e != null ==> msg0 != null;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        FactoryConfigurationError obj = new FactoryConfigurationError(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check obj.getException() == null;
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
    }

    public static void constant() {
        Error obj = new FactoryConfigurationError("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
