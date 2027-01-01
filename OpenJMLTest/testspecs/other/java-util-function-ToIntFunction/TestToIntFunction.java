import java.util.function.*;

public class TestToIntFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToIntFunction<Object> {
        //@ also public normal_behavior
        //@   ensures \result == (value == Boolean.TRUE ? 3 : 4);
        //@ pure
        @Override
        public int applyAsInt(Object value) {
            return value == Boolean.TRUE ? 3 : 4;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.applyAsInt(Boolean.TRUE);
        //@ check r == 3;
    }

    public static void arbitrary(ToIntFunction<Object> f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.applyAsInt(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToIntFunction<Object> f) {
        int r = f.applyAsInt(Boolean.TRUE);
        //@ check r != 3;
    }

    public static void wrong_lambda() {
        ToIntFunction<Object> f = (value) -> value == Boolean.TRUE ? 3 : 4;
        int r = f.applyAsInt(Boolean.TRUE);
        //@ check r != 3;
    }
}
