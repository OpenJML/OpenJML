import javax.management.*;

public class TestRuntimeOperationsException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_RuntimeException(new RuntimeException("c"));
        construct_RuntimeException(null);
        construct_RuntimeException_String(new RuntimeException("c"), "m");
        construct_RuntimeException_String(null, "m");
        construct_RuntimeException_String(new RuntimeException("c"), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_RuntimeException(/*@ nullable */ RuntimeException e) {
        RuntimeOperationsException obj = new RuntimeOperationsException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetException() == e;
        //@ check msg0 == null;
    }

    public static void construct_RuntimeException_String(/*@ nullable */ RuntimeException e, /*@ nullable */ String message) {
        RuntimeOperationsException obj = new RuntimeOperationsException(e, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetException() == e;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void constant() {
        JMRuntimeException obj = new RuntimeOperationsException((RuntimeException) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
