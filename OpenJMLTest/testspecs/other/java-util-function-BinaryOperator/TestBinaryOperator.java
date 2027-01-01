import java.util.function.*;
import java.util.Comparator;

public class TestBinaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        minBy(Comparator.naturalOrder());
        maxBy(Comparator.naturalOrder());
        minBy_null();
        maxBy_null();
        System.out.println("DONE");
    }

    static class Impl implements BinaryOperator<Object> {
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

    public static void arbitrary(BinaryOperator<Object> f) {
        int[] a = { 5 };
        int k = 7;
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(BinaryOperator<Object> f) {
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check r != Boolean.FALSE;
    }

    public static void wrong_lambda() {
        BinaryOperator<Object> f = (t, u) -> t == Boolean.TRUE ? u : t;
        /*@ nullable */ Object r = f.apply(Boolean.TRUE, Boolean.FALSE);
        //@ check r != Boolean.FALSE;
    }

    public static void minBy(Comparator<Integer> c) {
        BinaryOperator<Integer> g = BinaryOperator.minBy(c);
        //@ check g != null;
    }

    public static void maxBy(Comparator<Integer> c) {
        BinaryOperator<Integer> g = BinaryOperator.maxBy(c);
        //@ check g != null;
    }

    public static void minBy_null() {
        boolean thrown = false;
        try {
            BinaryOperator.minBy(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }

    public static void maxBy_null() {
        boolean thrown = false;
        try {
            BinaryOperator.maxBy(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }
}
