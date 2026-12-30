import java.text.spi.*;
import java.text.Collator;
import java.util.Locale;

public class TestCollatorProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instance(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends CollatorProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public Collator getInstance(Locale l) { return Collator.getInstance(l); }
    }

    public static void instance(CollatorProvider p) {
        Collator a = p.getInstance(Locale.US);
        //@ check a != null;
    }
}
