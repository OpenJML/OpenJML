import java.security.AlgorithmParameters;
import java.security.GeneralSecurityException;
import java.security.NoSuchAlgorithmException;
import java.security.spec.AlgorithmParameterSpec;
import javax.crypto.Cipher;
import javax.crypto.ExemptionMechanism;
import javax.crypto.spec.SecretKeySpec;

// Tests the constants and queries of Cipher (#1566).
// Each wrong_ method makes one false claim, which must be reported.
public class TestCipherGetters {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        constants();
        getters();
        outputSize();
        ivFresh();
        maxAllowed();
        wrong_blockSize();
        wrong_iv();
        wrong_maxAllowedKeyLength();
        System.out.println("DONE");
    }

    public static void constants() throws GeneralSecurityException {
        //@ check Cipher.ENCRYPT_MODE == 1 && Cipher.DECRYPT_MODE == 2 && Cipher.WRAP_MODE == 3 && Cipher.UNWRAP_MODE == 4;
        //@ check Cipher.PUBLIC_KEY == 1 && Cipher.PRIVATE_KEY == 2 && Cipher.SECRET_KEY == 3;
    }

    public static void getters() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        String s = c.getAlgorithm();
        //@ check s.equals("AES/ECB/PKCS5Padding");
        java.security.Provider p = c.getProvider();
        //@ check p != null;
        int n = c.getBlockSize();
        //@ check n >= 0;
        byte /*@ nullable */ [] iv = c.getIV();
        /*@ nullable */ AlgorithmParameters a = c.getParameters();
        /*@ nullable */ ExemptionMechanism m = c.getExemptionMechanism();
        String t = c.toString();
        //@ check t != null;
    }

    public static void outputSize() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        int n = c.getOutputSize(5);
        //@ check n >= 0;
    }

    public static void ivFresh() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/CBC/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte /*@ nullable */ [] a = c.getIV();
        byte /*@ nullable */ [] b = c.getIV();
        //@ check a == null || a != b;
    }

    public static void maxAllowed() throws GeneralSecurityException {
        int n = Cipher.getMaxAllowedKeyLength("AES");
        /*@ nullable */ AlgorithmParameterSpec p = Cipher.getMaxAllowedParameterSpec("AES");
    }

    public static void wrong_blockSize() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        int n = c.getBlockSize();
        //@ check n == 8;
    }

    public static void wrong_iv() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte /*@ nullable */ [] iv = c.getIV();
        //@ check iv != null;
    }

    public static void wrong_maxAllowedKeyLength() throws GeneralSecurityException {
        boolean threw = false;
        try {
            Cipher.getMaxAllowedKeyLength("AES/CBC");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
