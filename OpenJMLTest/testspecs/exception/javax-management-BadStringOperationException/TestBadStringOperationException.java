import javax.management.*;

public class TestBadStringOperationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        strings();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String message) {
        BadStringOperationException obj = new BadStringOperationException(message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //-RAC@ check obj.op == message;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void strings() {
        BadStringOperationException obj = new BadStringOperationException("m");
        String s = obj.toString();
        //@ check s != null;
    }
}
