import java.util.function.*;

public class TestLongPredicate {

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

    static class Impl implements LongPredicate {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2);
        //@ pure
        @Override
        public boolean test(long value) {
            return value > 2;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        boolean r = f.test(3L);
        //@ check r;
    }

    public static void arbitrary(LongPredicate f) {
        int[] a = { 5 };
        int k = 7;
        boolean r = f.test(3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongPredicate f) {
        boolean r = f.test(3L);
        //@ check !r;
    }

    public static void wrong_lambda() {
        LongPredicate f = (value) -> value > 2;
        boolean r = f.test(3L);
        //@ check !r;
    }

    public static void and() {
        LongPredicate f = new Impl();
        LongPredicate g = f.and(f);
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
        LongPredicate f = new Impl();
        LongPredicate g = f.or(f);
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
        LongPredicate f = new Impl();
        LongPredicate g = f.negate();
        //@ check g != null;
    }
}
