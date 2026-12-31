import java.util.spi.*;
import java.util.*;

public class TestAbstractResourceBundleProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        System.out.println("DONE");
    }

    static class Sample extends AbstractResourceBundleProvider {
        //@ public normal_behavior
        //@ pure
        public Sample() { }
    }
    static AbstractResourceBundleProvider sample() {
        return new Sample();
    }

    public static void use(AbstractResourceBundleProvider p) {
        try {
            /*@ nullable */ ResourceBundle b = p.getBundle("no.such.Bundle", Locale.US);
            boolean c = b == null || b != null;
            //@ check c;
        } catch (RuntimeException e) {
        }
    }
}
