import java.security.GeneralSecurityException;
import java.security.KeyFactory;
import java.security.NoSuchAlgorithmException;
import java.security.spec.InvalidKeySpecException;
import java.security.spec.X509EncodedKeySpec;

// Tests the getInstance and generatePublic methods of KeyFactory (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestKeyFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        wrong_getInstance();
        wrong_getInstanceDH();
        wrong_generatePublic();
        algorithm();
        provider();
        wrong_algorithm();
        givenProvider();
        wrong_getInstanceProviderName();
        keys();
        wrong_generatePrivate();
        wrong_translateKey();
        System.out.println("DONE");
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            KeyFactory.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceDH() throws GeneralSecurityException {
        Object f = KeyFactory.getInstance("DH");
        boolean b = f instanceof javax.crypto.interfaces.DHPublicKey;
        //@ check b;
    }

    public static void wrong_generatePublic() throws GeneralSecurityException {
        KeyFactory f = KeyFactory.getInstance("RSA");
        byte[] b = new byte[3];
        X509EncodedKeySpec s = new X509EncodedKeySpec(b);
        boolean threw = false;
        try {
            f.generatePublic(s);
        } catch (InvalidKeySpecException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void algorithm() throws GeneralSecurityException {
        KeyFactory a = KeyFactory.getInstance("RSA");
        String s = a.getAlgorithm();
        //@ check s.equals("RSA");
    }

    public static void provider() throws GeneralSecurityException {
        KeyFactory a = KeyFactory.getInstance("RSA");
        Object p = a.getProvider();
        Object q = a.getProvider();
        //@ check p == q;
    }

    public static void wrong_algorithm() throws GeneralSecurityException {
        KeyFactory a = KeyFactory.getInstance("RSA");
        String s = a.getAlgorithm();
        //@ check s.equals("NOPE");
    }

    public static void givenProvider() throws Exception {
        KeyFactory a = KeyFactory.getInstance("RSA");
        java.security.Provider p = a.getProvider();
        KeyFactory b = KeyFactory.getInstance("RSA", p);
        //@ check a != b;
        String s = b.getAlgorithm();
        //@ check s.equals("RSA");
    }

    public static void wrong_getInstanceProviderName() throws Exception {
        boolean threw = false;
        try {
            KeyFactory.getInstance("RSA", "NOPE");
        } catch (java.security.NoSuchProviderException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void keys() throws Exception {
        KeyFactory f = KeyFactory.getInstance("RSA");
        java.security.KeyPairGenerator g = java.security.KeyPairGenerator.getInstance("RSA");
        java.security.KeyPair k = g.generateKeyPair();
        java.security.PublicKey q = k.getPublic();
        java.security.spec.RSAPublicKeySpec s = f.getKeySpec(q, java.security.spec.RSAPublicKeySpec.class);
        //@ check s != null;
        java.security.Key t = f.translateKey(q);
        //@ check t != null;
    }

    public static void wrong_generatePrivate() throws Exception {
        KeyFactory f = KeyFactory.getInstance("RSA");
        byte[] b = new byte[3];
        X509EncodedKeySpec s = new X509EncodedKeySpec(b);
        boolean threw = false;
        try {
            f.generatePrivate(s);
        } catch (InvalidKeySpecException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_translateKey() throws Exception {
        KeyFactory f = KeyFactory.getInstance("RSA");
        byte[] b = new byte[16];
        java.security.Key k = new javax.crypto.spec.SecretKeySpec(b, "AES");
        boolean threw = false;
        try {
            f.translateKey(k);
        } catch (java.security.InvalidKeyException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
