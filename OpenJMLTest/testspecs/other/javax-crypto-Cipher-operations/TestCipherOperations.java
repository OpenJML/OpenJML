import java.security.GeneralSecurityException;
import javax.crypto.Cipher;
import javax.crypto.spec.SecretKeySpec;

// Tests the other doFinal methods of Cipher (#1566).
// Each wrong_ method makes one false claim, which must be reported.
public class TestCipherOperations {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        doFinals();
        doFinalOutputs();
        buffers();
        System.out.println("DONE");
    }

    public static void doFinals() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[16];
        byte[] r = c.doFinal();
        //@ check r != null;
        r = c.doFinal(b, 0, 16);
        //@ check r != b;
    }

    public static void doFinalOutputs() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        byte[] b = new byte[16];
        byte[] out = new byte[64];
        int n = c.doFinal(b, 0, 16, out);
        //@ check 0 <= n && n <= 64;
        c.update(b);
        n = c.doFinal(out, 32);
        //@ check 0 <= n && n <= 32;
    }

    public static void buffers() throws GeneralSecurityException {
        Cipher c = Cipher.getInstance("AES/ECB/PKCS5Padding");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.ENCRYPT_MODE, k);
        java.nio.ByteBuffer in = java.nio.ByteBuffer.allocate(16);
        java.nio.ByteBuffer out = java.nio.ByteBuffer.allocate(64);
        int n = c.doFinal(in, out);
        //@ check n >= 0;
    }
}
