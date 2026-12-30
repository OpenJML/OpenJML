
// Tests of the constants of java.lang.Double
public class TestDouble {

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
        //@ check Double.SIZE == 64 && Double.BYTES == 8 && Double.PRECISION == 53;
    }

    public static void nan() {
        //@ check Double.isNaN(Double.NaN);
        //@ check Double.NaN != Double.NaN;
    }

    public static void limits() {
        //@ check 0 < Double.MIN_VALUE < Double.MIN_NORMAL < Double.MAX_VALUE;
        boolean b = Double.MAX_VALUE < Double.POSITIVE_INFINITY && Double.NEGATIVE_INFINITY < -Double.MAX_VALUE;
        //@ check b;
    }

    public static void constable() {
        Double d = 1.5;
        java.util.Optional<Double> o = d.describeConstable();
        //@ check o.isPresent() && o.get() == d;
        //@ check d.resolveConstantDesc(null) == d;
    }

    public static void wrong_sizes() {
        //@ check Double.SIZE == 8;
    }

    public static void wrong_nan() {
        //@ check Double.NaN == Double.NaN;
    }

    public static void wrong_minValue() {
        //@ check Double.MIN_VALUE < 0;
    }
}
