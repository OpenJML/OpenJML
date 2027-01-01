import java.util.function.*;

public class TestLongBinaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements LongBinaryOperator {
        //@ also public normal_behavior
        //@   ensures \result == (left > right ? left : right);
        //@ pure
        @Override
        public long applyAsLong(long left, long right) {
            return left > right ? left : right;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.applyAsLong(3L, 4L);
        //@ check r == 4L;
    }

    public static void arbitrary(LongBinaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.applyAsLong(3L, 4L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongBinaryOperator f) {
        long r = f.applyAsLong(3L, 4L);
        //@ check r != 4L;
    }

    public static void wrong_lambda() {
        LongBinaryOperator f = (left, right) -> left > right ? left : right;
        long r = f.applyAsLong(3L, 4L);
        //@ check r != 4L;
    }
}
