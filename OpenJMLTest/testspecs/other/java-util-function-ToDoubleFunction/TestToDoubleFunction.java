import java.util.function.*;

public class TestToDoubleFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToDoubleFunction<Object> {
        //@ also public normal_behavior
        //@   ensures \result == (value == Boolean.TRUE ? 1.0 : 2.0);
        //@ pure
        @Override
        public double applyAsDouble(Object value) {
            return value == Boolean.TRUE ? 1.0 : 2.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(Boolean.TRUE);
        //@ check r == 1.0;
    }

    public static void arbitrary(ToDoubleFunction<Object> f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToDoubleFunction<Object> f) {
        double r = f.applyAsDouble(Boolean.TRUE);
        //@ check r != 1.0;
    }

    public static void wrong_lambda() {
        ToDoubleFunction<Object> f = (value) -> value == Boolean.TRUE ? 1.0 : 2.0;
        double r = f.applyAsDouble(Boolean.TRUE);
        //@ check r != 1.0;
    }
}
