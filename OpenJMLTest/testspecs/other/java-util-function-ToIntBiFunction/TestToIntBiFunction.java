import java.util.function.*;

public class TestToIntBiFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToIntBiFunction<Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == u ? 3 : 4);
        //@ pure
        @Override
        public int applyAsInt(Object t, Object u) {
            return t == u ? 3 : 4;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.applyAsInt(Boolean.TRUE, Boolean.TRUE);
        //@ check r == 3;
    }

    public static void arbitrary(ToIntBiFunction<Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.applyAsInt(Boolean.TRUE, Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToIntBiFunction<Object, Object> f) {
        int r = f.applyAsInt(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3;
    }

    public static void wrong_lambda() {
        ToIntBiFunction<Object, Object> f = (t, u) -> t == u ? 3 : 4;
        int r = f.applyAsInt(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3;
    }
}
