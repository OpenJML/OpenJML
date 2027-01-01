import java.util.function.*;

public class TestPredicate {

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
        isEqual();
        not();
        not_null();
        System.out.println("DONE");
    }

    static class Impl implements Predicate<Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == Boolean.TRUE);
        //@ pure
        @Override
        public boolean test(Object t) {
            return t == Boolean.TRUE;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        boolean r = f.test(Boolean.TRUE);
        //@ check r;
    }

    public static void arbitrary(Predicate<Object> f) {
        int[] a = { 5 };
        int k = 7;
        boolean r = f.test(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(Predicate<Object> f) {
        boolean r = f.test(Boolean.TRUE);
        //@ check !r;
    }

    public static void wrong_lambda() {
        Predicate<Object> f = (t) -> t == Boolean.TRUE;
        boolean r = f.test(Boolean.TRUE);
        //@ check !r;
    }

    public static void and() {
        Predicate<Object> f = new Impl();
        Predicate<Object> g = f.and(f);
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
        Predicate<Object> f = new Impl();
        Predicate<Object> g = f.or(f);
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
        Predicate<Object> f = new Impl();
        Predicate<Object> g = f.negate();
        //@ check g != null;
    }

    public static void isEqual() {
        Predicate<Object> g = Predicate.isEqual(Boolean.TRUE);
        //@ check g != null;
        Predicate<Object> h = Predicate.isEqual(null);
        //@ check h != null;
    }

    public static void not() {
        Predicate<Object> f = new Impl();
        Predicate<Object> g = Predicate.not(f);
        //@ check g != null;
    }

    public static void not_null() {
        boolean thrown = false;
        try {
            Predicate.not(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }
}
