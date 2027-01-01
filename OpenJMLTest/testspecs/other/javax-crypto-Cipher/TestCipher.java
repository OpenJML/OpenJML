import java.security.GeneralSecurityException;
import java.security.InvalidAlgorithmParameterException;
import java.security.InvalidParameterException;
import java.security.NoSuchAlgorithmException;
import java.security.NoSuchProviderException;
import javax.crypto.Cipher;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;

// Tests the getInstance, init, update, doFinal and updateAAD methods of Cipher (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestCipher {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        instance();
        wrong_getInstance();
        wrong_getInstanceProviderName();
        wrong_getInstanceProvider();
        uninitialized();
        uninitializedRange();
        uninitializedDoFinal();
        uninitializedAAD();
        badMode();
        updateEmpty();
        updateOutput();
        doFinalFresh();
        wrong_badMode();
        wrong_initParameters();
        wrong_updateEmpty();
        wrong_updateRange();
        wrong_updateRangeOutput();
        wrong_updateShortOutput();
        wrong_updateWrapMode();
        wrong_doFinal();
        wrong_doFinalLength();
        wrong_doFinalOutput();
        wrong_updateAAD();
        wrong_updateAADRange();
        System.out.println("DONE");
    }

    public static void instance() throws GeneralSecurityException {
        Cipher a = Cipher.getInstance("AES");
        Cipher b = Cipher.getInstance("AES");
        //@ check a != null && a != b;
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            Cipher.getInstance("NOPE");
        } catch (GeneralSecurityException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProviderName() throws GeneralSecurityException {
        boolean threw = false;
        try {
            Cipher.getInstance("AES", "NOPE");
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
            Cipher.getInstance("NOPE", p);
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void uninitialized() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.update(b);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedRange() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.update(b, -1, 5);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedDoFinal() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.doFinal(b);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedAAD() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.updateAAD(b);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void badMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        boolean threw = false;
        try {
            c.init(0, k);
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void updateEmpty() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[0];
        byte /*@ nullable */ [] r = c.update(b);
        //@ check r == null;
    }

    public static void updateOutput() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[32];
        byte[] out = new byte[40];
        int n = c.update(b, 0, 32, out, 4);
        //@ check 0 <= n && n <= 36;
        //@ check out[0] == 0;
    }

    public static void doFinalFresh() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        byte[] r = c.doFinal(b);
        //@ check r != b;
    }

    public static void wrong_badMode() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        boolean threw = false;
        try {
            c.init(99, k);
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initParameters() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        byte[] ivb = new byte[16];
        IvParameterSpec iv = new IvParameterSpec(ivb);
        boolean threw = false;
        try {
            c.init(Cipher.ENCRYPT_MODE, k, iv);
        } catch (InvalidAlgorithmParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateEmpty() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[0];
        byte /*@ nullable */ [] r = c.update(b);
        //@ check r != null;
    }

    public static void wrong_updateRange() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.update(b, -1, 5);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateRangeOutput() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        byte[] out = new byte[32];
        boolean threw = false;
        try {
            c.update(b, 5, 5, out);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateShortOutput() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[32];
        byte[] out = new byte[1];
        boolean threw = false;
        try {
            c.update(b, 0, 32, out, 0);
        } catch (javax.crypto.ShortBufferException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateWrapMode() throws GeneralSecurityException {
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
        //@ check !threw;
    }

    public static void wrong_doFinal() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.DECRYPT_MODE, k);
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.doFinal(b);
        } catch (javax.crypto.IllegalBlockSizeException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_doFinalLength() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        byte[] r = c.doFinal(b);
        //@ check r.length == b.length;
    }

    public static void wrong_doFinalOutput() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.DECRYPT_MODE, k);
        byte[] b = new byte[9];
        byte[] out = new byte[32];
        boolean threw = false;
        try {
            c.doFinal(b, 0, 9, out, 0);
        } catch (javax.crypto.IllegalBlockSizeException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateAAD() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.updateAAD(b);
        } catch (UnsupportedOperationException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_updateAADRange() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[9];
        boolean threw = false;
        try {
            c.updateAAD(b, 0, 10);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
