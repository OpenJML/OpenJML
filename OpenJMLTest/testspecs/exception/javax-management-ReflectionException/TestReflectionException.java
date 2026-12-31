import javax.management.*;

public class TestReflectionException {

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

    public static void construct_Exception(/*@ nullable */ Exception e) {
        ReflectionException obj = new ReflectionException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetException() == e;
        //@ check msg0 == null;
    }

    public static void construct_Exception_String(/*@ nullable */ Exception e, /*@ nullable */ String message) {
        ReflectionException obj = new ReflectionException(e, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetException() == e;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void constant() {
        JMException obj = new ReflectionException((Exception) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
