import java.util.function.*;

public class TestToLongBiFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToLongBiFunction<Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == u ? 3L : 4L);
        //@ pure
        @Override
        public long applyAsLong(Object t, Object u) {
            return t == u ? 3L : 4L;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.applyAsLong(Boolean.TRUE, Boolean.TRUE);
        //@ check r == 3L;
    }

    public static void arbitrary(ToLongBiFunction<Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.applyAsLong(Boolean.TRUE, Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToLongBiFunction<Object, Object> f) {
        long r = f.applyAsLong(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3L;
    }

    public static void wrong_lambda() {
        ToLongBiFunction<Object, Object> f = (t, u) -> t == u ? 3L : 4L;
        long r = f.applyAsLong(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3L;
    }
}
