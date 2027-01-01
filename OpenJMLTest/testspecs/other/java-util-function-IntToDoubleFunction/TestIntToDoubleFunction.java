import java.util.function.*;

public class TestIntToDoubleFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements IntToDoubleFunction {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2 ? 4.0 : 5.0);
        //@ pure
        @Override
        public double applyAsDouble(int value) {
            return value > 2 ? 4.0 : 5.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(3);
        //@ check r == 4.0;
    }

    public static void arbitrary(IntToDoubleFunction f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(3);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntToDoubleFunction f) {
        double r = f.applyAsDouble(3);
        //@ check r != 4.0;
    }

    public static void wrong_lambda() {
        IntToDoubleFunction f = (value) -> value > 2 ? 4.0 : 5.0;
        double r = f.applyAsDouble(3);
        //@ check r != 4.0;
    }
}
