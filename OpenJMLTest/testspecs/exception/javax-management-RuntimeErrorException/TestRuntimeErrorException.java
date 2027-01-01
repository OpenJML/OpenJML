import javax.management.*;

public class TestRuntimeErrorException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Error(new Error("c"));
        construct_Error(null);
        construct_Error_String(new Error("c"), "m");
        construct_Error_String(null, "m");
        construct_Error_String(new Error("c"), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_Error(/*@ nullable */ Error e) {
        RuntimeErrorException obj = new RuntimeErrorException(e);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetError() == e;
        //@ check msg0 == null;
    }

    public static void construct_Error_String(/*@ nullable */ Error e, /*@ nullable */ String message) {
        RuntimeErrorException obj = new RuntimeErrorException(e, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == e;
        //@ check obj.getTargetError() == e;
        //@ check (message == null ? msg0 == null : message.equals(msg0));
    }

    public static void constant() {
        JMRuntimeException obj = new RuntimeErrorException((Error) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
