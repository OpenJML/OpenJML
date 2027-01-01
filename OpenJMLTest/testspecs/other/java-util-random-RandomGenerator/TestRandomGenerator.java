import java.util.random.RandomGenerator;
import java.util.*;

@org.jmlspecs.annotation.NullableByDefault
public class TestRandomGenerator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc();
        doubles();
        floats();
        gaussian();
        emptyDoubleRange();
        emptyFloatRange();
        nanDoubleRange();
        infiniteDoubleOrigin();
        negativeDeviation();
        wrong_emptyDoubleRange();
        wrong_infiniteDouble();
        wrong_infiniteDoubleRange();
        wrong_infiniteFloat();
        wrong_infiniteFloatRange();
        wrong_negativeDeviation();
        wrong_negativeRange();
        //@ print "DONE";
        nextBytes(RandomGenerator.getDefault(), new byte[4]);
        nextBytesNull(RandomGenerator.getDefault(), null);
        streams(RandomGenerator.getDefault(), 3);
        badStream(RandomGenerator.getDefault(), -1);
        badInts(RandomGenerator.getDefault());
        badLongs(RandomGenerator.getDefault());
        badDoubles(RandomGenerator.getDefault());
        split(RandomGenerator.SplittableGenerator.of("L64X128MixRandom"));
        splitNull(RandomGenerator.SplittableGenerator.of("L64X128MixRandom"), null);
        jump(RandomGenerator.LeapableGenerator.of("Xoshiro256PlusPlus"));
        copyAndJump(RandomGenerator.LeapableGenerator.of("Xoshiro256PlusPlus"));
        ofStreamableNull(null);
        ofSplittableNull(null);
        ofJumpableNull(null);
        ofLeapableNull(null);
        ofArbitrarilyJumpableNull(null);
        badJumps(RandomGenerator.LeapableGenerator.of("Xoshiro256PlusPlus"), -1);
        badLeaps(RandomGenerator.LeapableGenerator.of("Xoshiro256PlusPlus"), -1);
    }

    public static void esc() {
        var a = RandomGenerator.getDefault();
        //@ check a != null;
    }

    public static void wrong_esc() {
        var a = RandomGenerator.getDefault();
        //@ check a == null;
    }

    public static void doubles() {
        RandomGenerator a = RandomGenerator.getDefault();
        double d = a.nextDouble(-5.0, 0.5);
        //@ check -5.0 <= d < 0.5;
        double e = a.nextDouble(2.0);
        //@ check 0 <= e < 2.0;
    }

    public static void floats() {
        RandomGenerator a = RandomGenerator.getDefault();
        float d = a.nextFloat(-5.0f, 0.5f);
        //@ check -5.0f <= d < 0.5f;
        float e = a.nextFloat(2.0f);
        //@ check 0 <= e < 2.0f;
    }

    public static void gaussian() {
        RandomGenerator a = RandomGenerator.getDefault();
        a.nextGaussian(1.0, 0.0);
        a.nextGaussian(-1.0, 2.0);
        a.nextGaussian(0.0, Double.NaN);
    }

    public static void emptyDoubleRange() {
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(5.0, 3.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void emptyFloatRange() {
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextFloat(5.0f, 5.0f);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nanDoubleRange() {
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(Double.NaN, 3.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void infiniteDoubleOrigin() {
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(Double.NEGATIVE_INFINITY, 3.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void negativeDeviation() {
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextGaussian(0.0, -1.0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_emptyDoubleRange() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(5.0, 3.0);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_infiniteDouble() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(Double.POSITIVE_INFINITY);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_infiniteDoubleRange() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextDouble(0.0, Double.POSITIVE_INFINITY);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_infiniteFloat() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextFloat(Float.POSITIVE_INFINITY);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_infiniteFloatRange() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextFloat(0.0f, Float.POSITIVE_INFINITY);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_negativeDeviation() {
        boolean threw = false;
        try {
            RandomGenerator a = RandomGenerator.getDefault();
            a.nextGaussian(0.0, -1.0);
        } catch (IllegalArgumentException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_negativeRange() {
        RandomGenerator a = RandomGenerator.getDefault();
        double d = a.nextDouble(-5.0, -1.0);
        //@ check d >= 0;
    }

    public static void nextBytes(/*@ non_null */ RandomGenerator g, byte /*@ non_null */ [] b) {
        g.nextBytes(b);
        //@ check b.length == \old(b.length);
    }

    public static void nextBytesNull(/*@ non_null */ RandomGenerator g, byte /*@ nullable */ [] b) {
        //@ assume b == null;
        try {
            g.nextBytes(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void streams(/*@ non_null */ RandomGenerator g, long n) {
        //@ assume n >= 0;
        Object a = g.ints(n);
        Object b = g.longs(n, 1L, 5L);
        Object c = g.doubles(n, 0.0, 1.0);
        //@ check a != null && b != null && c != null;
    }

    public static void badStream(/*@ non_null */ RandomGenerator g, long n) {
        //@ assume n < 0;
        try {
            g.ints(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badInts(/*@ non_null */ RandomGenerator g) {
        try {
            g.ints(5, 5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLongs(/*@ non_null */ RandomGenerator g) {
        try {
            g.longs(3L, 5L, 4L);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badDoubles(/*@ non_null */ RandomGenerator g) {
        try {
            g.doubles(1.0, Double.POSITIVE_INFINITY);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void split(/*@ non_null */ RandomGenerator.SplittableGenerator g) {
        RandomGenerator.SplittableGenerator h = g.split();
        RandomGenerator.SplittableGenerator k = g.split(h);
        //@ check h != g && k != g;
    }

    public static void splitNull(/*@ non_null */ RandomGenerator.SplittableGenerator g, /*@ nullable */ RandomGenerator.SplittableGenerator s) {
        //@ assume s == null;
        try {
            g.split(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void jump(/*@ non_null */ RandomGenerator.LeapableGenerator g) {
        RandomGenerator.LeapableGenerator h = g.copy();
        g.jump();
        g.leap();
        double d = g.jumpDistance();
        double e = g.leapDistance();
        //@ check h != g && d > 0 && e > 0;
    }

    public static void copyAndJump(/*@ non_null */ RandomGenerator.LeapableGenerator g) {
        RandomGenerator h = g.copyAndJump();
        RandomGenerator k = g.copyAndLeap();
        //@ check h != g && k != g;
    }

    public static void ofStreamableNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGenerator.StreamableGenerator.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofSplittableNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGenerator.SplittableGenerator.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofJumpableNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGenerator.JumpableGenerator.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofLeapableNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGenerator.LeapableGenerator.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofArbitrarilyJumpableNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGenerator.ArbitrarilyJumpableGenerator.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void badJumps(/*@ non_null */ RandomGenerator.LeapableGenerator g, long n) {
        //@ assume n < 0;
        try {
            g.jumps(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLeaps(/*@ non_null */ RandomGenerator.LeapableGenerator g, long n) {
        //@ assume n < 0;
        try {
            g.leaps(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
