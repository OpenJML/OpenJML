import java.security.InvalidParameterException;
import java.security.Provider;
import java.security.Security;
import java.util.Set;

// Tests Security (#1566).
// Each wrong_ method makes one false claim, which must be reported.
public class TestSecurity {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        providers();
        nullName();
        filter();
        install();
        properties();
        algorithms();
        wrong_provider();
        wrong_filter();
        wrong_badFilter();
        wrong_property();
        System.out.println("DONE");
    }

    public static void providers() {
        Provider[] a = Security.getProviders();
        Provider[] b = Security.getProviders();
        //@ check a != b;
        if (a.length > 0) {
            Provider p = a[0];
            //@ check p != null;
        }
    }

    public static void nullName() {
        /*@ nullable */ Provider p = Security.getProvider(null);
        //@ check p == null;
    }

    public static void filter() {
        Provider /*@ nullable */ [] a = Security.getProviders("Signature.SHA256withRSA");
        //@ check a == null || a.length > 0;
    }

    public static void install() {
        /*@ nullable */ Provider p = Security.getProvider("SUN");
        if (p != null) {
            int i = Security.addProvider(p);
            //@ check i == -1 || i >= 1;
            i = Security.insertProviderAt(p, 1);
            //@ check i == -1 || i >= 1;
        }
        Security.removeProvider("NOPE");
    }

    public static void properties() {
        Security.setProperty("org.jmlspecs.test", "x");
        /*@ nullable */ String s = Security.getProperty("org.jmlspecs.test");
    }

    public static void algorithms() {
        Set<String> s = Security.getAlgorithms("Cipher");
        //@ check s != null;
        s = Security.getAlgorithms(null);
        //@ check s != null;
    }

    public static void wrong_provider() {
        /*@ nullable */ Provider p = Security.getProvider("NOPE");
        //@ check p != null;
    }

    public static void wrong_filter() {
        Provider /*@ nullable */ [] a = Security.getProviders("Signature.NOPE");
        //@ check a != null;
    }

    public static void wrong_badFilter() {
        boolean threw = false;
        try {
            Security.getProviders("NOPE");
        } catch (InvalidParameterException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_property() {
        /*@ nullable */ String s = Security.getProperty("NOPE");
        //@ check s != null;
    }
}
