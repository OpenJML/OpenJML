import java.util.function.*;

public class TestIntToLongFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements IntToLongFunction {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2 ? 4L : 5L);
        //@ pure
        @Override
        public long applyAsLong(int value) {
            return value > 2 ? 4L : 5L;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.applyAsLong(3);
        //@ check r == 4L;
    }

    public static void arbitrary(IntToLongFunction f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.applyAsLong(3);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntToLongFunction f) {
        long r = f.applyAsLong(3);
        //@ check r != 4L;
    }

    public static void wrong_lambda() {
        IntToLongFunction f = (value) -> value > 2 ? 4L : 5L;
        long r = f.applyAsLong(3);
        //@ check r != 4L;
    }
}
