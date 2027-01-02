import java.security.spec.InvalidParameterSpecException;
import java.security.AlgorithmParameters;
import java.security.GeneralSecurityException;
import java.security.NoSuchAlgorithmException;
import java.security.NoSuchProviderException;

// Tests the AlgorithmParameters.getInstance methods (#1433).
// Each wrong_ method makes one false claim, which must be reported.
public class TestAlgorithmParameters {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        instance();
        wrong_getInstance();
        wrong_getInstanceProviderName();
        wrong_getInstanceProvider();
        getters();
        wrong_getAlgorithm();
        givenProvider();
        encoded();
        encodedFormat();
        parameterSpec();
        initTwice();
        initTwiceEncoded();
        uninitialized();
        uninitializedFormat();
        uninitializedSpec();
        wrong_init();
        wrong_initSpec();
        wrong_parameterSpec();
        System.out.println("DONE");
    }

    public static void instance() throws GeneralSecurityException {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        AlgorithmParameters b = AlgorithmParameters.getInstance("AES");
        //@ check a != null && a != b;
    }

    public static void wrong_getInstance() {
        boolean threw = false;
        try {
            AlgorithmParameters.getInstance("NOPE");
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_getInstanceProviderName() throws GeneralSecurityException {
        boolean threw = false;
        try {
            AlgorithmParameters.getInstance("AES", "NOPE");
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
            AlgorithmParameters.getInstance("NOPE", p);
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void getters() throws GeneralSecurityException {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        String s = a.getAlgorithm();
        String t = a.getAlgorithm();
        //@ check s == t && s.equals("AES");
        Object p = a.getProvider();
        Object q = a.getProvider();
        //@ check p != null && p == q;
    }

    public static void wrong_getAlgorithm() throws GeneralSecurityException {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        String s = a.getAlgorithm();
        //@ check s.equals("NOPE");
    }

    public static void givenProvider() throws GeneralSecurityException {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        java.security.Provider p = a.getProvider();
        AlgorithmParameters b = AlgorithmParameters.getInstance("AES", p);
        java.security.Provider q = b.getProvider();
        //@ check p == q;
    }

    public static void encoded() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        byte[] b = a.getEncoded();
        byte[] c = a.getEncoded();
        //@ check b != c;
        AlgorithmParameters d = AlgorithmParameters.getInstance("AES");
        d.init(b);
        String t = d.toString();
        //@ check t != null;
    }

    public static void encodedFormat() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        byte[] b = a.getEncoded(null);
        AlgorithmParameters d = AlgorithmParameters.getInstance("AES");
        d.init(b, null);
        byte[] c = d.getEncoded(null);
        //@ check c != null;
    }

    public static void parameterSpec() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        javax.crypto.spec.IvParameterSpec r = a.getParameterSpec(javax.crypto.spec.IvParameterSpec.class);
        //@ check r != null;
    }

    public static void initTwice() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        boolean threw = false;
        try {
            a.init(s);
        } catch (InvalidParameterSpecException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void initTwiceEncoded() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        byte[] b = a.getEncoded();
        boolean threw = false;
        try {
            a.init(b);
        } catch (java.io.IOException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitialized() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        boolean threw = false;
        try {
            a.getEncoded();
        } catch (java.io.IOException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedFormat() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        boolean threw = false;
        try {
            a.getEncoded(null);
        } catch (java.io.IOException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void uninitializedSpec() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        boolean threw = false;
        try {
            a.getParameterSpec(javax.crypto.spec.IvParameterSpec.class);
        } catch (InvalidParameterSpecException e) {
            threw = true;
        }
        //@ check threw;
    }

    public static void wrong_init() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] b = new byte[3];
        boolean threw = false;
        try {
            a.init(b);
        } catch (java.io.IOException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_initSpec() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        java.security.spec.AlgorithmParameterSpec s = new java.security.spec.ECGenParameterSpec("secp256r1");
        boolean threw = false;
        try {
            a.init(s);
        } catch (InvalidParameterSpecException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_parameterSpec() throws Exception {
        AlgorithmParameters a = AlgorithmParameters.getInstance("AES");
        byte[] iv = new byte[16];
        javax.crypto.spec.IvParameterSpec s = new javax.crypto.spec.IvParameterSpec(iv);
        a.init(s);
        boolean threw = false;
        try {
            a.getParameterSpec(java.security.spec.ECGenParameterSpec.class);
        } catch (InvalidParameterSpecException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
