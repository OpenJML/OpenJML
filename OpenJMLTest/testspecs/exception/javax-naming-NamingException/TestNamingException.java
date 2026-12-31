import javax.naming.*;

public class TestNamingException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_noargs();
        constant();
        names(new LdapNameMaker().make("cn=a"));
        resolvedObj("o");
        rootCause(new Exception("c"));
        explanation("m");
        explanation(null);
        append(new LdapNameMaker().make("cn=a"));
        strings();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        NamingException obj = new NamingException(explanation);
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

    public static void construct_noargs() {
        NamingException obj = new NamingException();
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

    public static void constant() {
        Exception obj = new NamingException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    static class LdapNameMaker {
        @org.jmlspecs.annotation.SkipEsc
        Name make(String s) {
            try { return new javax.naming.ldap.LdapName(s); } catch (InvalidNameException e) { throw new RuntimeException(e); }
        }
    }

    public static void names(Name n) {
        NamingException e = new NamingException("m");
        e.setResolvedName(n);
        //@ check e.getResolvedName() != null && e.getRemainingName() == null;
        e.setRemainingName(n);
        //@ check e.getRemainingName() != null;
        e.setResolvedName(null);
        //@ check e.getResolvedName() == null && e.getRemainingName() != null;
        e.setRemainingName(null);
        //@ check e.getRemainingName() == null;
    }

    public static void resolvedObj(Object o) {
        NamingException e = new NamingException("m");
        e.setResolvedObj(o);
        //@ check e.getResolvedObj() == o;
        e.setResolvedObj(null);
        //@ check e.getResolvedObj() == null;
    }

    public static void rootCause(Throwable c) {
        NamingException e = new NamingException("m");
        //@ check e.getRootCause() == null;
        e.setRootCause(c);
        //@ check e.getRootCause() == c && e.getCause() == c;
        e.setRootCause(e); // ignored
        //@ check e.getRootCause() == c;
        e.setRootCause(null);
        //@ check e.getRootCause() == null && e.getCause() == null;
        e.initCause(c);
        //@ check e.getRootCause() == c;
    }

    public static void explanation(/*@ nullable */ String m) {
        NamingException e = new NamingException(m);
        /*@ nullable */ String x = e.getExplanation();
        //@ check m == null ? x == null : m.equals(x);
    }

    public static void append(Name n) {
        NamingException e = new NamingException("m");
        e.appendRemainingComponent(null);
        e.appendRemainingName(null);
        //@ check e.getRemainingName() == null;
        e.appendRemainingName(n);
        /*@ nullable */ Name r = e.getRemainingName();
        //@ check r != null;
        try {
            e.appendRemainingComponent("cn=b");
        } catch (IllegalArgumentException x) {
        }
        //@ check e.getRemainingName() == r;
    }

    public static void strings() {
        NamingException e = new NamingException("m");
        String s = e.toString();
        String t = e.toString(true);
        //@ check s != null && t != null;
    }
}
