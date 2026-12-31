import java.util.spi.*;
import java.util.*;

public class TestResourceBundleControlProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static ResourceBundleControlProvider sample() {
        return b -> null;
    }

    public static void use(ResourceBundleControlProvider p) {
        try {
            /*@ nullable */ ResourceBundle.Control b = p.getControl("x");
            boolean c = b == null || b != null;
            //@ check c;
        } catch (RuntimeException e) {
        }
    }
}
