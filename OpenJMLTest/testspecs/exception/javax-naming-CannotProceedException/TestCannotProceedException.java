import java.util.Hashtable;
import javax.naming.*;

public class TestCannotProceedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_noargs();
        constant();
        values(new java.util.Hashtable<String,String>(), new CompositeName(), null);
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        CannotProceedException obj = new CannotProceedException(explanation);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getRemainingNewName() == null;
        //@ check obj.getEnvironment() == null;
        //@ check obj.getAltName() == null;
        //@ check obj.getAltNameCtx() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_noargs() {
        CannotProceedException obj = new CannotProceedException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getRemainingNewName() == null;
        //@ check obj.getEnvironment() == null;
        //@ check obj.getAltName() == null;
        //@ check obj.getAltNameCtx() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        NamingException obj = new CannotProceedException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void values(java.util.Hashtable<?,?> env, Name n, /*@ nullable */ Context c) {
        CannotProceedException e = new CannotProceedException("m");
        e.setEnvironment(env);
        e.setRemainingNewName(n);
        e.setAltName(n);
        e.setAltNameCtx(c);
        //@ check e.getEnvironment() == env && e.getRemainingNewName() != null && e.getAltName() == n && e.getAltNameCtx() == c;
        e.setRemainingNewName(null);
        e.setAltName(null);
        e.setEnvironment(null);
        //@ check e.getEnvironment() == null && e.getRemainingNewName() == null && e.getAltName() == null;
    }
}
