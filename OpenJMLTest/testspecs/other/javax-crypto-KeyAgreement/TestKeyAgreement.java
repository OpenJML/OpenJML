import java.security.GeneralSecurityException;
import java.security.InvalidAlgorithmParameterException;
import java.security.InvalidKeyException;
import java.security.NoSuchAlgorithmException;
import javax.crypto.KeyAgreement;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;

// Tests the getInstance, init, doPhase and generateSecret methods of KeyAgreement (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestKeyAgreement {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        wrong_getInstance();
        wrong_init();
        wrong_initParameters();
        wrong_doPhase();
        wrong_doPhaseNull();
        wrong_generateSecret();
        algorithm();
        wrong_algorithm();
        givenProvider();
        wrong_getInstanceProviderName();
        wrong_generateSecretOutput();
        wrong_generateSecretKey();
        java.security.KeyPair k = java.security.KeyPairGenerator.getInstance("EC").generateKeyPair();
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        a.init(k.getPrivate());
        a.doPhase(k.getPublic(), true);
        secretOutput(a);
        System.out.println("DONE");
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            KeyAgreement.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_init() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        byte[] kb = new byte[16];
        SecretKeySpec k = new SecretKeySpec(kb, "AES");
        boolean threw = false;
        try {
            a.init(k);
        } catch (InvalidKeyException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initParameters() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        java.security.KeyPair ec = java.security.KeyPairGenerator.getInstance("EC").generateKeyPair();
        java.security.PrivateKey p = ec.getPrivate();
        byte[] ivb = new byte[16];
        IvParameterSpec iv = new IvParameterSpec(ivb);
        boolean threw = false;
        try {
            a.init(p, iv);
        } catch (InvalidAlgorithmParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_doPhase() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        java.security.KeyPair ec = java.security.KeyPairGenerator.getInstance("EC").generateKeyPair();
        java.security.PublicKey p = ec.getPublic();
        boolean threw = false;
        try {
            a.doPhase(p, true);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_doPhaseNull() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        java.security.KeyPair ec = java.security.KeyPairGenerator.getInstance("EC").generateKeyPair();
        java.security.PrivateKey p = ec.getPrivate();
        java.security.PublicKey q = ec.getPublic();
        a.init(p);
        /*@ nullable */ java.security.Key r = a.doPhase(q, true);
        //@ check r != null;
    }

    public static void wrong_generateSecret() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        boolean threw = false;
        try {
            a.generateSecret();
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void algorithm() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        String s = a.getAlgorithm();
        //@ check s.equals("ECDH");
    }

    public static void wrong_algorithm() throws GeneralSecurityException {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        String s = a.getAlgorithm();
        //@ check s.equals("NOPE");
    }

    public static void givenProvider() throws Exception {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        java.security.Provider p = a.getProvider();
        KeyAgreement b = KeyAgreement.getInstance("ECDH", p);
        //@ check a != b;
        String s = b.getAlgorithm();
        //@ check s.equals("ECDH");
    }

    public static void wrong_getInstanceProviderName() throws Exception {
        boolean threw = false;
        try {
            KeyAgreement.getInstance("ECDH", "NOPE");
        } catch (java.security.NoSuchProviderException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_generateSecretOutput() throws Exception {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        byte[] b = new byte[64];
        boolean threw = false;
        try {
            a.generateSecret(b, 0);
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_generateSecretKey() throws Exception {
        KeyAgreement a = KeyAgreement.getInstance("ECDH");
        boolean threw = false;
        try {
            a.generateSecret("TlsPremasterSecret");
        } catch (IllegalStateException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void secretOutput(KeyAgreement a) throws Exception {
        byte[] b = new byte[100];
        int n = a.generateSecret(b, 10);
        //@ check 0 <= n && n <= 90;
        //@ check b[0] == 0;
    }
}
