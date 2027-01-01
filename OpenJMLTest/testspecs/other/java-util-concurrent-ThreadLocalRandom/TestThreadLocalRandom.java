import java.util.concurrent.*;
import java.util.*;

public class TestThreadLocalRandom {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nextBytes(ThreadLocalRandom.current(), new byte[4]);
        nextBytesNull(ThreadLocalRandom.current(), null);
        streams(ThreadLocalRandom.current(), 3);
        badStream(ThreadLocalRandom.current(), -1);
        badInts(ThreadLocalRandom.current());
        badLongs(ThreadLocalRandom.current());
        badDoubles(ThreadLocalRandom.current());
        bounded(ThreadLocalRandom.current(), 7);
        ranges(ThreadLocalRandom.current());
        badBound(ThreadLocalRandom.current(), 0);
        badRange(ThreadLocalRandom.current());
        setSeed(ThreadLocalRandom.current(), 5);
        asRandom();
        System.out.println("DONE");
    }

    public static void nextBytes(ThreadLocalRandom g, byte[] b) {
        g.nextBytes(b);
        //@ check b.length == \old(b.length);
    }

    public static void nextBytesNull(ThreadLocalRandom g, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            g.nextBytes(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void streams(ThreadLocalRandom g, long n) {
        //@ assume n >= 0;
        Object a = g.ints(n);
        Object b = g.longs(n, 1L, 5L);
        Object c = g.doubles(n, 0.0, 1.0);
        //@ check a != null && b != null && c != null;
    }

    public static void badStream(ThreadLocalRandom g, long n) {
        //@ assume n < 0;
        try {
            g.ints(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInts(ThreadLocalRandom g) {
        try {
            g.ints(5, 5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLongs(ThreadLocalRandom g) {
        try {
            g.longs(3L, 5L, 4L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDoubles(ThreadLocalRandom g) {
        try {
            g.doubles(1.0, Double.POSITIVE_INFINITY);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void bounded(ThreadLocalRandom r, int n) {
        //@ assume n > 0;
        int a = r.nextInt(n);
        long b = r.nextLong(n);
        //@ check 0 <= a && a < n && 0 <= b && b < n;
    }

    public static void ranges(ThreadLocalRandom r) {
        int a = r.nextInt(-3, 4);
        long b = r.nextLong(-3, 4);
        double c = r.nextDouble(1.0, 2.0);
        float d = r.nextFloat();
        //@ check -3 <= a && a < 4 && -3 <= b && b < 4;
        //@ check 1.0 <= c && c < 2.0 && 0 <= d && d < 1.0;
    }

    public static void badBound(ThreadLocalRandom r, int n) {
        //@ assume n <= 0;
        try {
            r.nextInt(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badRange(ThreadLocalRandom r) {
        try {
            r.nextLong(4L, 4L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void setSeed(ThreadLocalRandom r, long n) {
        try {
            r.setSeed(n);
            //@ unreachable;
        } catch (UnsupportedOperationException e) {
        }
    }

    public static void asRandom() {
        Random r = ThreadLocalRandom.current();
        int a = r.nextInt(5);
        //@ check 0 <= a && a < 5;
    }
}
