import java.util.function.*;

public class TestDoublePredicate {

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

    static class Impl implements DoublePredicate {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2);
        //@ pure
        @Override
        public boolean test(double value) {
            return value > 2;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        boolean r = f.test(3.0);
        //@ check r;
    }

    public static void arbitrary(DoublePredicate f) {
        int[] a = { 5 };
        int k = 7;
        boolean r = f.test(3.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoublePredicate f) {
        boolean r = f.test(3.0);
        //@ check !r;
    }

    public static void wrong_lambda() {
        DoublePredicate f = (value) -> value > 2;
        boolean r = f.test(3.0);
        //@ check !r;
    }

    public static void and() {
        DoublePredicate f = new Impl();
        DoublePredicate g = f.and(f);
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
        DoublePredicate f = new Impl();
        DoublePredicate g = f.or(f);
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
        DoublePredicate f = new Impl();
        DoublePredicate g = f.negate();
        //@ check g != null;
    }
}
