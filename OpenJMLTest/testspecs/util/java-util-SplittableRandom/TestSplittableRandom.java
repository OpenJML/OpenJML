import java.util.*;

public class TestSplittableRandom {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nextBytes(new SplittableRandom(5), new byte[4]);
        nextBytesNull(new SplittableRandom(5), null);
        streams(new SplittableRandom(5), 3);
        badStream(new SplittableRandom(5), -1);
        badInts(new SplittableRandom(5));
        badLongs(new SplittableRandom(5));
        badDoubles(new SplittableRandom(5));
        bounded(new SplittableRandom(5), 7);
        ranges(new SplittableRandom(5));
        badBound(new SplittableRandom(5), 0);
        badRange(new SplittableRandom(5));
        makers();
        splitNull(new SplittableRandom(5), null);
        badSplits(new SplittableRandom(5), -1);
        System.out.println("DONE");
    }

    public static void nextBytes(SplittableRandom g, byte[] b) {
        g.nextBytes(b);
        //@ check b.length == \old(b.length);
    }

    public static void nextBytesNull(SplittableRandom g, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            g.nextBytes(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void streams(SplittableRandom g, long n) {
        //@ assume n >= 0;
        Object a = g.ints(n);
        Object b = g.longs(n, 1L, 5L);
        Object c = g.doubles(n, 0.0, 1.0);
        //@ check a != null && b != null && c != null;
    }

    public static void badStream(SplittableRandom g, long n) {
        //@ assume n < 0;
        try {
            g.ints(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInts(SplittableRandom g) {
        try {
            g.ints(5, 5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLongs(SplittableRandom g) {
        try {
            g.longs(3L, 5L, 4L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDoubles(SplittableRandom g) {
        try {
            g.doubles(1.0, Double.POSITIVE_INFINITY);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void bounded(SplittableRandom r, int n) {
        //@ assume n > 0;
        int a = r.nextInt(n);
        long b = r.nextLong(n);
        //@ check 0 <= a && a < n && 0 <= b && b < n;
    }

    public static void ranges(SplittableRandom r) {
        int a = r.nextInt(-3, 4);
        long b = r.nextLong(-3, 4);
        double c = r.nextDouble(1.0, 2.0);
        float d = r.nextFloat();
        //@ check -3 <= a && a < 4 && -3 <= b && b < 4;
        //@ check 1.0 <= c && c < 2.0 && 0 <= d && d < 1.0;
    }

    public static void badBound(SplittableRandom r, int n) {
        //@ assume n <= 0;
        try {
            r.nextInt(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badRange(SplittableRandom r) {
        try {
            r.nextLong(4L, 4L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void makers() {
        SplittableRandom a = new SplittableRandom();
        SplittableRandom b = new SplittableRandom(5);
        SplittableRandom c = a.split();
        SplittableRandom d = a.split(b);
        //@ check a != b && c != a && d != a;
    }

    public static void splitNull(SplittableRandom r, /*@ nullable */ SplittableRandom s) {
        //@ assume s == null;
        try {
            r.split(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badSplits(SplittableRandom r, long n) {
        //@ assume n < 0;
        try {
            r.splits(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
