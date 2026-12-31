import java.text.spi.*;
import java.text.BreakIterator;
import java.util.Locale;

public class TestBreakIteratorProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        instances(new Provider());
        System.out.println("DONE");
    }

    // Any provider: the instances are those of the JDK
    static class Provider extends BreakIteratorProvider {
        public Provider() { }
        public Locale[] getAvailableLocales() { return new Locale[]{ Locale.US }; }
        @org.jmlspecs.annotation.SkipEsc public BreakIterator getWordInstance(Locale l) { return BreakIterator.getWordInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public BreakIterator getLineInstance(Locale l) { return BreakIterator.getLineInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public BreakIterator getCharacterInstance(Locale l) { return BreakIterator.getCharacterInstance(l); }
        @org.jmlspecs.annotation.SkipEsc public BreakIterator getSentenceInstance(Locale l) { return BreakIterator.getSentenceInstance(l); }
    }

    public static void instances(BreakIteratorProvider p) {
        BreakIterator a = p.getWordInstance(Locale.US), b = p.getLineInstance(Locale.US);
        BreakIterator c = p.getCharacterInstance(Locale.US), d = p.getSentenceInstance(Locale.US);
        //@ check a != null & b != null & c != null & d != null;
    }
}
