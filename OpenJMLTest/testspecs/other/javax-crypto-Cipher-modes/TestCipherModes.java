import java.security.GeneralSecurityException;
import java.security.InvalidParameterException;
import javax.crypto.Cipher;
import javax.crypto.spec.SecretKeySpec;

// Tests the initialization and mode of a Cipher (#1566).
// Each wrong_ method makes one false claim, which must be reported.
public class TestCipherModes {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        updateWrapMode();
        doFinalUnwrapMode();
        wrapEncryptMode();
        unwrapWrapMode();
        uninitializedWrap();
        uninitializedOutputSize();
        failedInit();
        badKeyType();
        modeKept();
        wrapUnwrap();
        wrong_mode();
        wrong_unwrapKey();
        System.out.println("DONE");
    }

    public static void updateWrapMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.WRAP_MODE, k);
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.update(b);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void doFinalUnwrapMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.UNWRAP_MODE, k);
        boolean threw = false;
        try {
            c.doFinal();
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrapEncryptMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        boolean threw = false;
        try {
            c.wrap(k);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void unwrapWrapMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.WRAP_MODE, k);
        boolean threw = false;
        try {
            c.unwrap(kb, "AES", Cipher.SECRET_KEY);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedWrap() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        boolean threw = false;
        try {
            c.wrap(k);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedOutputSize() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        boolean threw = false;
        try {
            c.getOutputSize(5);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void failedInit() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        try {
            c.init(0, k);
        } catch (InvalidParameterException e) {
        }
        boolean threw = false;
        try {
            c.doFinal();
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void badKeyType() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.UNWRAP_MODE, k);
        boolean threw = false;
        try {
            c.unwrap(kb, "AES", 7);
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void modeKept() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.WRAP_MODE, k);
        byte[] w = c.wrap(k);
        //@ check w != kb;
        boolean threw = false;
        try {
            c.update(w);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrapUnwrap() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.WRAP_MODE, k);
        byte[] w = c.wrap(k);
        c.init(Cipher.UNWRAP_MODE, k);
        java.security.Key u = c.unwrap(w, "AES", Cipher.SECRET_KEY);
        //@ check u != null;
    }

    public static void wrong_mode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        boolean threw = false;
        try {
            c.doFinal();
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_unwrapKey() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.UNWRAP_MODE, k);
        boolean threw = false;
        try {
            c.unwrap(kb, "AES", Cipher.SECRET_KEY);
        } catch (java.security.InvalidKeyException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
