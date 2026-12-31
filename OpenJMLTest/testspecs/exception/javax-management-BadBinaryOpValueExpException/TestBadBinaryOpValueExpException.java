import javax.management.*;

public class TestBadBinaryOpValueExpException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_ValueExp(javax.management.Query.value("v"));
        construct_ValueExp(null);
        strings();
        System.out.println("DONE");
    }

    public static void construct_ValueExp(/*@ nullable */ ValueExp exp) {
        BadBinaryOpValueExpException obj = new BadBinaryOpValueExpException(exp);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getExp() == exp;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void strings() {
        BadBinaryOpValueExpException obj = new BadBinaryOpValueExpException(null);
        String s = obj.toString();
        //@ check s != null;
    }
}
