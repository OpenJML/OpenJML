import java.util.stream.*;
import java.util.*;

public class TestStreamSupport {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        streamNull(null);
        streamNullSupplier();
        intStreamNull(null);
        longStreamNull(null);
        doubleStreamNull(null);
        System.out.println("DONE");
    }

    public static void make() {
        Object a = StreamSupport.stream(Spliterators.<String>emptySpliterator(), false);
        Object b = StreamSupport.intStream(Spliterators.emptyIntSpliterator(), false);
        Object c = StreamSupport.longStream(() -> Spliterators.emptyLongSpliterator(), 0, true);
        //@ check a != b && b != c;
    }

    public static void streamNull(/*@ nullable */ Spliterator<String> s) {
        //@ assume s == null;
        try {
            StreamSupport.stream(s, false);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void streamNullSupplier() {
        try {
            StreamSupport.stream(null, 0, false);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void intStreamNull(/*@ nullable */ Spliterator.OfInt s) {
        //@ assume s == null;
        try {
            StreamSupport.intStream(s, false);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void longStreamNull(/*@ nullable */ Spliterator.OfLong s) {
        //@ assume s == null;
        try {
            StreamSupport.longStream(s, false);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void doubleStreamNull(/*@ nullable */ Spliterator.OfDouble s) {
        //@ assume s == null;
        try {
            StreamSupport.doubleStream(s, false);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
