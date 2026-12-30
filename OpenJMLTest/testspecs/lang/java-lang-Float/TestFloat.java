
// Tests of the constants of java.lang.Float
public class TestFloat {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        sizes();
        nan();
        limits();
        constable();
        wrong_sizes();
        wrong_nan();
        wrong_minValue();
        System.out.println("DONE");
    }

    public static void sizes() {
        //@ check Float.SIZE == 32 && Float.BYTES == 4 && Float.PRECISION == 24;
    }

    public static void nan() {
        //@ check Float.isNaN(Float.NaN);
        //@ check Float.NaN != Float.NaN;
    }

    public static void limits() {
        //@ check 0 < Float.MIN_VALUE < Float.MIN_NORMAL < Float.MAX_VALUE;
        boolean b = Float.MAX_VALUE < Float.POSITIVE_INFINITY && Float.NEGATIVE_INFINITY < -Float.MAX_VALUE;
        //@ check b;
    }

    public static void constable() {
        Float d = 1.5f;
        java.util.Optional<Float> o = d.describeConstable();
        //@ check o.isPresent() && o.get() == d;
        //@ check d.resolveConstantDesc(null) == d;
    }

    public static void wrong_sizes() {
        //@ check Float.SIZE == 4;
    }

    public static void wrong_nan() {
        //@ check Float.NaN == Float.NaN;
    }

    public static void wrong_minValue() {
        //@ check Float.MIN_VALUE < 0;
    }
}
