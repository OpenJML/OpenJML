import java.util.function.*;

public class TestDoubleUnaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        compose();
        compose_null();
        andThen();
        andThen_null();
        identity();
        System.out.println("DONE");
    }

    static class Impl implements DoubleUnaryOperator {
        //@ also public normal_behavior
        //@   ensures \result == (operand > 1.0 ? operand : 1.0);
        //@ pure
        @Override
        public double applyAsDouble(double operand) {
            return operand > 1.0 ? operand : 1.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(3.0);
        //@ check r == 3.0;
    }

    public static void arbitrary(DoubleUnaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(3.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoubleUnaryOperator f) {
        double r = f.applyAsDouble(3.0);
        //@ check r != 3.0;
    }

    public static void wrong_lambda() {
        DoubleUnaryOperator f = (operand) -> operand > 1.0 ? operand : 1.0;
        double r = f.applyAsDouble(3.0);
        //@ check r != 3.0;
    }

    public static void compose() {
        DoubleUnaryOperator f = new Impl();
        DoubleUnaryOperator g = f.compose(f);
        //@ check g != null;
    }

    public static void compose_null() {
        boolean thrown = false;
        try {
            new Impl().compose(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void andThen() {
        DoubleUnaryOperator f = new Impl();
        DoubleUnaryOperator g = f.andThen(f);
        //@ check g != null;
    }

    public static void andThen_null() {
        boolean thrown = false;
        try {
            new Impl().andThen(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void identity() {
        DoubleUnaryOperator g = DoubleUnaryOperator.identity();
        //@ check g != null;
    }
}
