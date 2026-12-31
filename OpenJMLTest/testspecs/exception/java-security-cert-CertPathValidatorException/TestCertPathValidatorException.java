import java.security.GeneralSecurityException;
import java.security.cert.*;

public class TestCertPathValidatorException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        construct_Throwable(new RuntimeException("c"));
        construct_Throwable(null);
        construct_String_Throwable("m", new RuntimeException("c"));
        construct_String_Throwable(null, new RuntimeException("c"));
        construct_String_Throwable("m", null);
        constant();
        noPath();
        values("m", new Exception("c"));
        values(null, null);
        badArguments();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        CertPathValidatorException obj = new CertPathValidatorException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == null;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        CertPathValidatorException obj = new CertPathValidatorException(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == null;
    }

    public static void construct_Throwable(/*@ nullable */ Throwable cause) {
        CertPathValidatorException obj = new CertPathValidatorException(cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (cause == null) == (msg0 == null);
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void construct_String_Throwable(/*@ nullable */ String msg, /*@ nullable */ Throwable cause) {
        CertPathValidatorException obj = new CertPathValidatorException(msg, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == cause;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        java.security.GeneralSecurityException obj = new CertPathValidatorException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void noPath() {
        CertPathValidatorException e = new CertPathValidatorException();
        CertPathValidatorException.Reason r = e.getReason();
        //@ check e.getCertPath() == null && e.getIndex() == -1 && r == CertPathValidatorException.BasicReason.UNSPECIFIED;
        e = new CertPathValidatorException("m");
        r = e.getReason();
        //@ check e.getCertPath() == null && e.getIndex() == -1 && r == CertPathValidatorException.BasicReason.UNSPECIFIED;
        e = new CertPathValidatorException(new Error());
        r = e.getReason();
        //@ check e.getCertPath() == null && e.getIndex() == -1 && r == CertPathValidatorException.BasicReason.UNSPECIFIED;
        e = new CertPathValidatorException("m", new Error());
        r = e.getReason();
        //@ check e.getCertPath() == null && e.getIndex() == -1 && r == CertPathValidatorException.BasicReason.UNSPECIFIED;
    }

    public static void values(/*@ nullable */ String m, /*@ nullable */ Throwable c) {
        CertPathValidatorException e = new CertPathValidatorException(m, c, null, -1);
        /*@ nullable */ String msg = e.getMessage();
        //@ check m == null ? msg == null : m.equals(msg);
        //@ check e.getCause() == c && e.getCertPath() == null && e.getIndex() == -1;
        //@ check e.getReason() == CertPathValidatorException.BasicReason.UNSPECIFIED;
        e = new CertPathValidatorException(m, c, null, -1, CertPathValidatorException.BasicReason.EXPIRED);
        //@ check e.getCause() == c && e.getCertPath() == null && e.getIndex() == -1;
        //@ check e.getReason() == CertPathValidatorException.BasicReason.EXPIRED;
    }

    public static void badArguments() {
        boolean thrown = false;
        try { new CertPathValidatorException("m", null, null, 0); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new CertPathValidatorException("m", null, null, -1, null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
