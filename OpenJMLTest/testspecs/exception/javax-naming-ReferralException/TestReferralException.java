import java.util.Hashtable;
import javax.naming.*;

public class TestReferralException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        new Sub("m");
        new Sub((String) null);
        new Sub();
        calls(new SubAll());
        System.out.println("DONE");
    }

    static class Sub extends ReferralException {

        Sub(/*@ nullable */ String explanation) {
            super(explanation);
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
            //@ check this.getCause() == null;
            //@ check this.getResolvedName() == null;
            //@ check this.getResolvedObj() == null;
            //@ check this.getRemainingName() == null;
            Throwable c2 = new Error();
            boolean thrown = false;
            try { this.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
            //@ check !thrown && this.getCause() == c2;
        }

        Sub() {
            super();
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check msg0 == null;
            //@ check this.getCause() == null;
            //@ check this.getResolvedName() == null;
            //@ check this.getResolvedObj() == null;
            //@ check this.getRemainingName() == null;
            Throwable c2 = new Error();
            boolean thrown = false;
            try { this.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
            //@ check !thrown && this.getCause() == c2;
        }
    }

    static class SubAll extends ReferralException {
        SubAll() { }
        public Object getReferralInfo() { return "info"; }
        public Context getReferralContext() throws NamingException { throw new NamingException("none"); }
        public Context getReferralContext(java.util.Hashtable<?,?> env) throws NamingException { throw new NamingException("none"); }
        public boolean skipReferral() { return false; }
        public void retryReferral() { }
    }

    public static void calls(ReferralException e) {
        try {
            Object info = e.getReferralInfo();
            //@ check info != null;
            boolean more = e.skipReferral();
            e.retryReferral();
            Context c = more ? e.getReferralContext(null) : e.getReferralContext();
            //@ check c != null;
        } catch (NamingException | RuntimeException x) {
        }
    }
}
