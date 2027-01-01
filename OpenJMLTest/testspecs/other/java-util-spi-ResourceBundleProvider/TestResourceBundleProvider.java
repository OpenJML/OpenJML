import java.util.spi.*;
import java.util.*;

public class TestResourceBundleProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static ResourceBundleProvider sample() {
        return (b, l) -> null;
    }

    public static void use(ResourceBundleProvider p) {
        try {
            /*@ nullable */ ResourceBundle b = p.getBundle("x", Locale.US);
            boolean c = b == null || b != null;
            //@ check c;
        } catch (RuntimeException e) {
        }
    }
}
