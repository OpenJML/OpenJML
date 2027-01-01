import java.util.*;
import java.util.function.IntConsumer;

public class TestPrimitiveIterator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ints(Spliterators.iterator(Spliterators.spliterator(new int[]{1}, 0)));
        longs(Spliterators.iterator(Spliterators.spliterator(new long[]{1}, 0)));
        doubles(Spliterators.iterator(Spliterators.spliterator(new double[]{1}, 0)));
        forEachNull(Spliterators.iterator(Spliterators.emptyIntSpliterator()), null);
        System.out.println("DONE");
    }

    public static void ints(PrimitiveIterator.OfInt i) {
        //@ assume i.hasNext();
        try {
            int n = i.nextInt();
            boolean b = i.hasNext();
            //@ check b == i.hasNext();
        } catch (NoSuchElementException e) {
        }
    }

    public static void longs(PrimitiveIterator.OfLong i) {
        //@ assume i.hasNext();
        try {
            long n = i.nextLong();
            boolean b = i.hasNext();
            //@ check b == i.hasNext();
        } catch (NoSuchElementException e) {
        }
    }

    public static void doubles(PrimitiveIterator.OfDouble i) {
        //@ assume i.hasNext();
        try {
            double n = i.nextDouble();
            boolean b = i.hasNext();
            //@ check b == i.hasNext();
        } catch (NoSuchElementException e) {
        }
    }

    public static void forEachNull(PrimitiveIterator.OfInt i, /*@ nullable */ IntConsumer c) {
        //@ assume c == null;
        try {
            i.forEachRemaining(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
