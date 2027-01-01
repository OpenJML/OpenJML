import java.util.function.*;

public class TestToLongFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToLongFunction<Object> {
        //@ also public normal_behavior
        //@   ensures \result == (value == Boolean.TRUE ? 3L : 4L);
        //@ pure
        @Override
        public long applyAsLong(Object value) {
            return value == Boolean.TRUE ? 3L : 4L;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.applyAsLong(Boolean.TRUE);
        //@ check r == 3L;
    }

    public static void arbitrary(ToLongFunction<Object> f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.applyAsLong(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToLongFunction<Object> f) {
        long r = f.applyAsLong(Boolean.TRUE);
        //@ check r != 3L;
    }

    public static void wrong_lambda() {
        ToLongFunction<Object> f = (value) -> value == Boolean.TRUE ? 3L : 4L;
        long r = f.applyAsLong(Boolean.TRUE);
        //@ check r != 3L;
    }
}
