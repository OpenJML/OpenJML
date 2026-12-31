import javax.management.*;

public class TestMBeanRegistrationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Exception(new Exception("c"));
        construct_Exception(null);
        construct_Exception_String(new Exception("c"), "m");
        construct_Exception_String(null, "m");
        construct_Exception_String(new Exception("c"), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_Exception(/*@ nullable */ java.lang.Exception e) {
        MBeanRegistrationException obj = new MBeanRegistrationException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check msg0 == null;
    }

    public static void construct_Exception_String(/*@ nullable */ java.lang.Exception e, /*@ nullable */ String message) {
        MBeanRegistrationException obj = new MBeanRegistrationException(e, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void constant() {
        MBeanException obj = new MBeanRegistrationException((java.lang.Exception) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
