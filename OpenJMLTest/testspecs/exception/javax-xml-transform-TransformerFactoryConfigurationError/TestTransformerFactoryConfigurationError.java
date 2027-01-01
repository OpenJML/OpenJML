import javax.xml.transform.*;

public class TestTransformerFactoryConfigurationError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Exception(new Exception("c"));
        null_Exception(new Exception("c"));
        construct_Exception_String(new Exception("c"), "m");
        construct_Exception_String(null, "m");
        construct_Exception_String(new Exception("c"), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        TransformerFactoryConfigurationError obj = new TransformerFactoryConfigurationError();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check obj.getException() == null;
        //@ check msg0 == null;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        TransformerFactoryConfigurationError obj = new TransformerFactoryConfigurationError(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check obj.getException() == null;
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
    }

    public static void construct_Exception(Exception e) {
        TransformerFactoryConfigurationError obj = new TransformerFactoryConfigurationError(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getException() == e;
        //@ check (e == null) == (msg0 == null);
    }

    public static void null_Exception(Exception e) {
        boolean thrown = false;
        try { new TransformerFactoryConfigurationError((Exception) null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void construct_Exception_String(/*@ nullable */ Exception e, /*@ nullable */ String msg) {
        TransformerFactoryConfigurationError obj = new TransformerFactoryConfigurationError(e, msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getException() == e;
        //@ check (msg != null | e == null) ==> ((msg == null ? msg0 == null : msg.equals(msg0)));
    }

    public static void constant() {
        Error obj = new TransformerFactoryConfigurationError("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
