import java.util.function.*;

public class TestIntBinaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements IntBinaryOperator {
        //@ also public normal_behavior
        //@   ensures \result == (left > right ? left : right);
        //@ pure
        @Override
        public int applyAsInt(int left, int right) {
            return left > right ? left : right;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.applyAsInt(3, 4);
        //@ check r == 4;
    }

    public static void arbitrary(IntBinaryOperator f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.applyAsInt(3, 4);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntBinaryOperator f) {
        int r = f.applyAsInt(3, 4);
        //@ check r != 4;
    }

    public static void wrong_lambda() {
        IntBinaryOperator f = (left, right) -> left > right ? left : right;
        int r = f.applyAsInt(3, 4);
        //@ check r != 4;
    }
}
