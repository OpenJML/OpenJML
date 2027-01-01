import java.util.function.*;

public class TestIntUnaryOperator {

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

    static class Impl implements IntUnaryOperator {
        //@ also public normal_behavior
        //@   ensures \result == (operand > 1 ? operand : 1);
        //@ pure
        @Override
        public int applyAsInt(int operand) {
            return operand > 1 ? operand : 1;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.applyAsInt(3);
        //@ check r == 3;
    }

    public static void arbitrary(IntUnaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.applyAsInt(3);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntUnaryOperator f) {
        int r = f.applyAsInt(3);
        //@ check r != 3;
    }

    public static void wrong_lambda() {
        IntUnaryOperator f = (operand) -> operand > 1 ? operand : 1;
        int r = f.applyAsInt(3);
        //@ check r != 3;
    }

    public static void compose() {
        IntUnaryOperator f = new Impl();
        IntUnaryOperator g = f.compose(f);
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
        IntUnaryOperator f = new Impl();
        IntUnaryOperator g = f.andThen(f);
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
        IntUnaryOperator g = IntUnaryOperator.identity();
        //@ check g != null;
    }
}
