import java.security.GeneralSecurityException;
import java.security.InvalidAlgorithmParameterException;
import java.security.InvalidKeyException;
import java.security.NoSuchAlgorithmException;
import java.security.NoSuchProviderException;
import javax.crypto.Mac;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;

// Tests the getInstance and init methods of Mac (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestMac {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        instance();
        wrong_getInstance();
        wrong_getInstanceProviderName();
        wrong_getInstanceProvider();
        wrong_init();
        wrong_initParameters();
        providerNotNull();
        System.out.println("DONE");
    }

    public static void instance() throws GeneralSecurityException {
        Mac a = Mac.getInstance("HmacSHA256");
        Mac b = Mac.getInstance("HmacSHA256");
        //@ check a != null && a != b;
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            Mac.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProviderName() throws GeneralSecurityException {
        boolean threw = false;
        try {
            Mac.getInstance("HmacSHA256", "NOPE");
        } catch (NoSuchProviderException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProvider() throws GeneralSecurityException {
        java.security./*@ nullable */ Provider p = java.security.Security.getProvider("SUN");
        //@ assume p != null;
        boolean threw = false;
        try {
            Mac.getInstance("NOPE", p);
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_init() throws GeneralSecurityException {
        Mac m = Mac.getInstance("HmacSHA256");
        java.security.KeyPair ec = java.security.KeyPairGenerator.getInstance("EC").generateKeyPair();
        java.security.PrivateKey p = ec.getPrivate();
        boolean threw = false;
        try {
            m.init(p);
        } catch (InvalidKeyException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initParameters() throws GeneralSecurityException {
        Mac m = Mac.getInstance("HmacSHA256");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        byte[] ivb = new byte[16];
        IvParameterSpec iv = new IvParameterSpec(ivb);
        boolean threw = false;
        try {
            m.init(k, iv);
        } catch (InvalidAlgorithmParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void providerNotNull() throws Exception {
        Mac m = Mac.getInstance("HmacSHA256");
        java.security.Provider p = m.getProvider();
        //@ check p != null;
    }
}
