import java.util.random.RandomGenerator;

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
}
