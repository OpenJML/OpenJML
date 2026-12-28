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
        java.security.Provider p = java.security.Security.getProvider("SUN");
        //@ assume p != null;
        boolean threw = false;
        try {
            AlgorithmParameters.getInstance("NOPE", p);
        } catch (NoSuchAlgorithmException e) {
            threw = true;
        }
        //@ check !threw;
    }
}
