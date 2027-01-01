import java.util.function.*;

public class TestDoubleBinaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements DoubleBinaryOperator {
        //@ also public normal_behavior
        //@   requires !Double.isNaN(left) && !Double.isNaN(right);
        //@   ensures \result == (left > right ? left : right);
        //@ pure
        @Override
        public double applyAsDouble(double left, double right) {
            return left > right ? left : right;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(3.0, 4.0);
        //@ check r == 4.0;
    }

    public static void arbitrary(DoubleBinaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(3.0, 4.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoubleBinaryOperator f) {
        double r = f.applyAsDouble(3.0, 4.0);
        //@ check r != 4.0;
    }

    public static void wrong_lambda() {
        DoubleBinaryOperator f = (left, right) -> left > right ? left : right;
        double r = f.applyAsDouble(3.0, 4.0);
        //@ check r != 4.0;
    }
}
