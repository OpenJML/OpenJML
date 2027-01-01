import java.security.GeneralSecurityException;
import javax.crypto.Cipher;
import javax.crypto.NullCipher;
import javax.crypto.spec.SecretKeySpec;

// Tests NullCipher, which needs no initialization (#1566).
public class TestNullCipher {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        uninitialized();
        anyMode();
        getters();
        wrong_provider();
        System.out.println("DONE");
    }

    public static void uninitialized() throws GeneralSecurityException {
        Cipher c = new NullCipher();
        byte[] b = new byte[9];
        byte[] r = c.doFinal(b);
        //@ check r != b;
        int n = c.getOutputSize(5);
        //@ check n >= 0;
    }

    public static void anyMode() throws GeneralSecurityException {
        Cipher c = new NullCipher();
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        c.init(Cipher.WRAP_MODE, k);
        byte[] b = new byte[9];
        byte[] r = c.doFinal(b);
        //@ check r != b;
    }

    public static void getters() {
        Cipher c = new NullCipher();
        /*@ nullable */ String s = c.getAlgorithm();
        //@ check s == null;
        String t = c.toString();
        //@ check t != null;
    }

    public static void wrong_provider() {
        Cipher c = new NullCipher();
        /*@ nullable */ Object p = c.getProvider();
        //@ check p != null;
    }
}
