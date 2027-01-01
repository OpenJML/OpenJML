import java.util.function.*;

public class TestDoubleToIntFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements DoubleToIntFunction {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2 ? 4 : 5);
        //@ pure
        @Override
        public int applyAsInt(double value) {
            return value > 2 ? 4 : 5;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.applyAsInt(3.0);
        //@ check r == 4;
    }

    public static void arbitrary(DoubleToIntFunction f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.applyAsInt(3.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoubleToIntFunction f) {
        int r = f.applyAsInt(3.0);
        //@ check r != 4;
    }

    public static void wrong_lambda() {
        DoubleToIntFunction f = (value) -> value > 2 ? 4 : 5;
        int r = f.applyAsInt(3.0);
        //@ check r != 4;
    }
}
