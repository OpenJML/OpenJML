import java.util.function.*;

public class TestLongUnaryOperator {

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

    static class Impl implements LongUnaryOperator {
        //@ also public normal_behavior
        //@   ensures \result == (operand > 1 ? operand : 1);
        //@ pure
        @Override
        public long applyAsLong(long operand) {
            return operand > 1 ? operand : 1;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.applyAsLong(3L);
        //@ check r == 3L;
    }

    public static void arbitrary(LongUnaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.applyAsLong(3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongUnaryOperator f) {
        long r = f.applyAsLong(3L);
        //@ check r != 3L;
    }

    public static void wrong_lambda() {
        LongUnaryOperator f = (operand) -> operand > 1 ? operand : 1;
        long r = f.applyAsLong(3L);
        //@ check r != 3L;
    }

    public static void compose() {
        LongUnaryOperator f = new Impl();
        LongUnaryOperator g = f.compose(f);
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
        LongUnaryOperator f = new Impl();
        LongUnaryOperator g = f.andThen(f);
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
        LongUnaryOperator g = LongUnaryOperator.identity();
        //@ check g != null;
    }
}
