import java.security.DigestException;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.security.NoSuchProviderException;

// Tests the MessageDigest methods that can throw a checked exception (#1358).
// Each wrong_ method makes one false claim, which must be reported.
public class TestMessageDigest {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        instance();
        digest();
        wrong_getInstance();
        wrong_getInstanceProviderName();
        wrong_getInstanceProvider();
        wrong_digest();
        System.out.println("DONE");
    }

    public static void instance() throws NoSuchAlgorithmException {
        MessageDigest a = MessageDigest.getInstance("SHA-256");
        MessageDigest b = MessageDigest.getInstance("SHA-256");
        //@ check a != null && a != b;
    }

    public static void digest() throws NoSuchAlgorithmException {
        MessageDigest a = MessageDigest.getInstance("SHA-256");
        a.update((byte) 1);
        byte[] x = a.digest();
        byte[] y = a.digest();
        //@ check x != y;
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            MessageDigest.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProviderName() throws NoSuchAlgorithmException {
        boolean threw = false;
        try {
            MessageDigest.getInstance("SHA-256", "NOPE");
        } catch (NoSuchProviderException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProvider() {
        boolean threw = false;
        try {
            MessageDigest.getInstance("NOPE", MessageDigest.getInstance("SHA-256").getProvider());
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_digest() throws NoSuchAlgorithmException {
        boolean threw = false;
        try {
            MessageDigest.getInstance("SHA-256").digest(new byte[1], 0, 1);
        } catch (DigestException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
