import javax.management.*;

public class TestBadAttributeValueExpException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Object("object");
        construct_Object(null);
        strings();
        System.out.println("DONE");
    }

    public static void construct_Object(/*@ nullable */ Object val) {
        BadAttributeValueExpException obj = new BadAttributeValueExpException(val);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void strings() {
        BadAttributeValueExpException obj = new BadAttributeValueExpException("v");
        String s = obj.toString();
        //@ check s != null;
    }
}
