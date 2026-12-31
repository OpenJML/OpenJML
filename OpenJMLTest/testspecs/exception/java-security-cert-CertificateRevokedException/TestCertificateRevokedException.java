import java.security.cert.*;
import java.util.Date;
import java.util.Map;
import javax.security.auth.x500.X500Principal;

public class TestCertificateRevokedException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values(new java.util.Date(5), CRLReason.UNSPECIFIED, new javax.security.auth.x500.X500Principal("CN=a"), new java.util.HashMap<>());
        nulls(new java.util.Date(5), CRLReason.UNSPECIFIED, new javax.security.auth.x500.X500Principal("CN=a"), new java.util.HashMap<>());
        System.out.println("DONE");
    }

    public static void values(Date date, CRLReason reason, X500Principal authority, Map<String, Extension> extensions) {
        CertificateRevokedException e = new CertificateRevokedException(date, reason, authority, extensions);
        //@ check e.getRevocationReason() == reason && e.getAuthorityName() == authority && e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        Date d1 = e.getRevocationDate();
        Date d2 = e.getRevocationDate();
        //@ check d1 != d2 && d1 != date;
        Map<String, Extension> m1 = e.getExtensions();
        Map<String, Extension> m2 = e.getExtensions();
        //@ check m1 != m2 && m1 != extensions;
        /*@ nullable */ Date v1 = e.getInvalidityDate();
        /*@ nullable */ Date v2 = e.getInvalidityDate();
        //@ check v1 != null ==> v1 != v2;
    }

    public static void nulls(Date date, CRLReason reason, X500Principal authority, Map<String, Extension> extensions) {
        boolean thrown = false;
        try { new CertificateRevokedException(null, reason, authority, extensions); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new CertificateRevokedException(date, null, authority, extensions); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new CertificateRevokedException(date, reason, null, extensions); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new CertificateRevokedException(date, reason, authority, null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }
}
