import java.util.function.*;

public class TestFunction {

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

    static class Impl implements Function<Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == Boolean.TRUE ? Boolean.FALSE : t);
        //@ pure
        @Override
        public Object apply(Object t) {
            return t == Boolean.TRUE ? Boolean.FALSE : t;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        Object r = f.apply(Boolean.TRUE);
        //@ check r == Boolean.FALSE;
    }

    public static void arbitrary(Function<Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        Object r = f.apply(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(Function<Object, Object> f) {
        Object r = f.apply(Boolean.TRUE);
        //@ check r != Boolean.FALSE;
    }

    public static void wrong_lambda() {
        Function<Object, Object> f = (t) -> t == Boolean.TRUE ? Boolean.FALSE : t;
        Object r = f.apply(Boolean.TRUE);
        //@ check r != Boolean.FALSE;
    }

    public static void compose() {
        Function<Object, Object> f = new Impl();
        Function<Object, Object> g = f.compose(f);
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
        Function<Object, Object> f = new Impl();
        Function<Object, Object> g = f.andThen(f);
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
        Function<Object, Object> g = Function.identity();
        //@ check g != null;
    }
}
