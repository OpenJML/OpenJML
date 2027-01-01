import java.util.function.*;

public class TestBiPredicate {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        and();
        and_null();
        or();
        or_null();
        negate();
        System.out.println("DONE");
    }

    static class Impl implements BiPredicate<Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == u);
        //@ pure
        @Override
        public boolean test(Object t, Object u) {
            return t == u;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        boolean r = f.test(Boolean.TRUE, Boolean.TRUE);
        //@ check r;
    }

    public static void arbitrary(BiPredicate<Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        boolean r = f.test(Boolean.TRUE, Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(BiPredicate<Object, Object> f) {
        boolean r = f.test(Boolean.TRUE, Boolean.TRUE);
        //@ check !r;
    }

    public static void wrong_lambda() {
        BiPredicate<Object, Object> f = (t, u) -> t == u;
        boolean r = f.test(Boolean.TRUE, Boolean.TRUE);
        //@ check !r;
    }

    public static void and() {
        BiPredicate<Object, Object> f = new Impl();
        BiPredicate<Object, Object> g = f.and(f);
        //@ check g != null;
    }

    public static void and_null() {
        boolean thrown = false;
        try {
            new Impl().and(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void or() {
        BiPredicate<Object, Object> f = new Impl();
        BiPredicate<Object, Object> g = f.or(f);
        //@ check g != null;
    }

    public static void or_null() {
        boolean thrown = false;
        try {
            new Impl().or(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void negate() {
        BiPredicate<Object, Object> f = new Impl();
        BiPredicate<Object, Object> g = f.negate();
        //@ check g != null;
    }
}
