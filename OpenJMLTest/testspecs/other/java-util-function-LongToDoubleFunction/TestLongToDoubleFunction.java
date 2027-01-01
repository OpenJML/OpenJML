import java.util.function.*;

public class TestLongToDoubleFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements LongToDoubleFunction {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2 ? 4.0 : 5.0);
        //@ pure
        @Override
        public double applyAsDouble(long value) {
            return value > 2 ? 4.0 : 5.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(3L);
        //@ check r == 4.0;
    }

    public static void arbitrary(LongToDoubleFunction f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongToDoubleFunction f) {
        double r = f.applyAsDouble(3L);
        //@ check r != 4.0;
    }

    public static void wrong_lambda() {
        LongToDoubleFunction f = (value) -> value > 2 ? 4.0 : 5.0;
        double r = f.applyAsDouble(3L);
        //@ check r != 4.0;
    }
}
