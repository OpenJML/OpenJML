import java.util.function.*;

public class TestUnaryOperator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        identity();
        System.out.println("DONE");
    }

    static class Impl implements UnaryOperator<Object> {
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

    public static void arbitrary(UnaryOperator<Object> f) {
        int[] a = { 5 };
        int k = 7;
        Object r = f.apply(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(UnaryOperator<Object> f) {
        Object r = f.apply(Boolean.TRUE);
        //@ check r != Boolean.FALSE;
    }

    public static void wrong_lambda() {
        UnaryOperator<Object> f = (t) -> t == Boolean.TRUE ? Boolean.FALSE : t;
        Object r = f.apply(Boolean.TRUE);
        //@ check r != Boolean.FALSE;
    }

    public static void identity() {
        UnaryOperator<Object> g = UnaryOperator.identity();
        //@ check g != null;
    }
}
