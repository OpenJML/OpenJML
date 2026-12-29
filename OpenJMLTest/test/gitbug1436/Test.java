// Cipher.update may return null if the input is too short to give a block (#1436). The JDK's providers return
// an empty array instead, so this is an ESC-only test: RAC would not report 'r != null'.
import java.security.GeneralSecurityException;
import javax.crypto.Cipher;
import javax.crypto.SecretKey;

public class Test {

    public static void empty(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[0];
        byte /*@ nullable */ [] r = c.update(b);
        //@ check r == null;
    }

    public static void emptyRange(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[3];
        byte /*@ nullable */ [] r = c.update(b, 1, 0);
        //@ check r == null;
    }

    public static void withNullCheck(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[3];
        byte /*@ nullable */ [] r = c.update(b);
        int n = r == null ? 0 : r.length;
        //@ check n >= 0 && r != b;
    }

    public static void mayBeNull(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[3];
        byte /*@ nullable */ [] r = c.update(b);
        //@ check r != null; // ERROR
    }

    public static void mayBeNonNull(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[3];
        byte /*@ nullable */ [] r = c.update(b);
        //@ check r == null; // ERROR
    }

    public static void mayBeNullRange(SecretKey k) throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[5];
        byte /*@ nullable */ [] r = c.update(b, 1, 3);
        //@ check r != null; // ERROR
    }
}
