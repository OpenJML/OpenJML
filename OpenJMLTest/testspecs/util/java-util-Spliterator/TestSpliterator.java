import java.util.*;
import java.util.function.Consumer;

public class TestSpliterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        characteristics(List.of("a").spliterator());
        sizes(List.of("a").spliterator());
        constants();
        advanceNull(new ArrayList<String>(List.of("a")).spliterator(), null);
        forEachNull(new ArrayList<String>(List.of("a")).spliterator(), null);
        noComparator(List.of("a").spliterator());
        System.out.println("DONE");
    }

    public static void characteristics(Spliterator<String> s) {
        int c = s.characteristics();
        boolean b = s.hasCharacteristics(c);
        boolean z = s.hasCharacteristics(0);
        //@ check b && z;
    }

    public static void sizes(Spliterator<String> s) {
        long n = s.estimateSize();
        long m = s.getExactSizeIfKnown();
        //@ check n >= 0 && m >= -1;
    }

    public static void constants() {
        //@ check Spliterator.ORDERED == 16 && Spliterator.DISTINCT == 1 && Spliterator.SORTED == 4 && Spliterator.SIZED == 64;
        //@ check Spliterator.NONNULL == 256 && Spliterator.IMMUTABLE == 1024 && Spliterator.CONCURRENT == 4096 && Spliterator.SUBSIZED == 16384;
    }

    public static void advanceNull(Spliterator<String> s, /*@ nullable */ Consumer<String> c) {
        //@ assume c == null;
        try {
            s.tryAdvance(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void forEachNull(Spliterator<String> s, /*@ nullable */ Consumer<String> c) {
        //@ assume c == null;
        try {
            s.forEachRemaining(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void noComparator(Spliterator<String> s) {
        try {
            /*@ nullable */ Comparator<? super String> c = s.getComparator();
            //@ check true;
        } catch (IllegalStateException e) {
        }
    }
}
