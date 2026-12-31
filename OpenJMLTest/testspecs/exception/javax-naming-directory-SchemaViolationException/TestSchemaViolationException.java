import javax.naming.directory.*;

public class TestSchemaViolationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SchemaViolationException obj = new SchemaViolationException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        SchemaViolationException obj = new SchemaViolationException(explanation);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        javax.naming.NamingException obj = new SchemaViolationException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
