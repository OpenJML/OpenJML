import java.security.AlgorithmParameterGenerator;
import java.security.GeneralSecurityException;
import java.security.NoSuchAlgorithmException;
import java.security.NoSuchProviderException;
import java.security.InvalidParameterException;
import java.security.SecureRandom;

// Tests the AlgorithmParameterGenerator.getInstance and init methods (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestAlgorithmParameterGenerator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        instance();
        wrong_getInstance();
        wrong_getInstanceProviderName();
        wrong_getInstanceProvider();
        wrong_init();
        wrong_initRandom();
        getters();
        wrong_getAlgorithm();
        givenProvider();
        generate();
        wrong_initSpec();
        wrong_initSpecRandom();
        System.out.println("DONE");
    }

    public static void instance() throws GeneralSecurityException {
        AlgorithmParameterGenerator a = AlgorithmParameterGenerator.getInstance("DH");
        AlgorithmParameterGenerator b = AlgorithmParameterGenerator.getInstance("DH");
        //@ check a != null && a != b;
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            AlgorithmParameterGenerator.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProviderName() throws GeneralSecurityException {
        boolean threw = false;
        try {
            AlgorithmParameterGenerator.getInstance("DH", "NOPE");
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
            AlgorithmParameterGenerator.getInstance("NOPE", p);
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_init() throws GeneralSecurityException {
        AlgorithmParameterGenerator g = AlgorithmParameterGenerator.getInstance("DH");
        boolean threw = false;
        try {
            g.init(7);
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initRandom() throws GeneralSecurityException {
        AlgorithmParameterGenerator g = AlgorithmParameterGenerator.getInstance("DH");
        SecureRandom r = new SecureRandom();
        boolean threw = false;
        try {
            g.init(7, r);
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void getters() throws GeneralSecurityException {
        AlgorithmParameterGenerator a = AlgorithmParameterGenerator.getInstance("DSA");
        String s = a.getAlgorithm();
        String t = a.getAlgorithm();
        //@ check s == t && s.equals("DSA");
        Object p = a.getProvider();
        Object q = a.getProvider();
        //@ check p != null && p == q;
    }

    public static void wrong_getAlgorithm() throws GeneralSecurityException {
        AlgorithmParameterGenerator a = AlgorithmParameterGenerator.getInstance("DSA");
        String s = a.getAlgorithm();
        //@ check s.equals("NOPE");
    }

    public static void givenProvider() throws GeneralSecurityException {
        AlgorithmParameterGenerator a = AlgorithmParameterGenerator.getInstance("DSA");
        java.security.Provider p = a.getProvider();
        AlgorithmParameterGenerator b = AlgorithmParameterGenerator.getInstance("DSA", p);
        java.security.Provider q = b.getProvider();
        //@ check p == q;
    }

    public static void generate() throws Exception {
        AlgorithmParameterGenerator g = AlgorithmParameterGenerator.getInstance("DSA");
        g.init(1024);
        java.security.AlgorithmParameters a = g.generateParameters();
        java.security.AlgorithmParameters b = g.generateParameters();
        //@ check a != b;
    }

    public static void wrong_initSpec() throws GeneralSecurityException {
        AlgorithmParameterGenerator g = AlgorithmParameterGenerator.getInstance("DSA");
        java.security.spec.AlgorithmParameterSpec s = new java.security.spec.ECGenParameterSpec("secp256r1");
        boolean threw = false;
        try {
            g.init(s);
        } catch (java.security.InvalidAlgorithmParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initSpecRandom() throws GeneralSecurityException {
        AlgorithmParameterGenerator g = AlgorithmParameterGenerator.getInstance("DSA");
        java.security.spec.AlgorithmParameterSpec s = new java.security.spec.ECGenParameterSpec("secp256r1");
        SecureRandom r = new SecureRandom();
        boolean threw = false;
        try {
            g.init(s, r);
        } catch (java.security.InvalidAlgorithmParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
