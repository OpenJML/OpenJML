import java.util.Hashtable;
import javax.naming.Context;
import javax.naming.NamingException;
import javax.naming.ReferralException;
import javax.naming.ldap.*;

public class TestLdapReferralException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        new Sub("m");
        new Sub((String) null);
        new Sub();
        calls(new SubAll());
        System.out.println("DONE");
    }

    static class Sub extends LdapReferralException {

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

    static class SubAll extends LdapReferralException {
        SubAll() { }
        public Object getReferralInfo() { return "info"; }
        public javax.naming.Context getReferralContext() throws javax.naming.NamingException { throw new javax.naming.NamingException("none"); }
        public javax.naming.Context getReferralContext(java.util.Hashtable<?,?> env) throws javax.naming.NamingException { throw new javax.naming.NamingException("none"); }
        public javax.naming.Context getReferralContext(java.util.Hashtable<?,?> env, Control[] c) throws javax.naming.NamingException { throw new javax.naming.NamingException("none"); }
        public boolean skipReferral() { return false; }
        public void retryReferral() { }
    }

    public static void calls(LdapReferralException e) {
        try {
            javax.naming.Context c = e.getReferralContext(null, null);
            //@ check c != null;
            c = e.getReferralContext(null);
            //@ check c != null;
            c = e.getReferralContext();
            //@ check c != null;
        } catch (javax.naming.NamingException | RuntimeException x) {
        }
    }
}
