import javax.management.*;

public class TestInvalidApplicationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Object("object");
        construct_Object(null);
        System.out.println("DONE");
    }

    public static void construct_Object(/*@ nullable */ Object val) {
        InvalidApplicationException obj = new InvalidApplicationException(val);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //-RAC@ check obj.val == val;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
