import java.util.function.*;

public class TestBiFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        andThen();
        andThen_null();
        System.out.println("DONE");
    }

    static class Impl implements BiFunction<Object, Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == Boolean.TRUE ? u : t);
        //@ pure
        @Override
        public Object apply(Object t, Object u) {
            return t == Boolean.TRUE ? u : t;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check r == Boolean.FALSE;
    }

    public static void arbitrary(BiFunction<Object, Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(BiFunction<Object, Object, Object> f) {
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check r != Boolean.FALSE;
    }

    public static void wrong_lambda() {
        BiFunction<Object, Object, Object> f = (t, u) -> t == Boolean.TRUE ? u : t;
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check r != Boolean.FALSE;
    }

    public static void andThen() {
        BiFunction<Object, Object, Object> f = new Impl();
        Function<Object, Object> h = x -> x;
        BiFunction<Object, Object, Object> g = f.andThen(h);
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
}
