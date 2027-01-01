import java.util.function.*;

public class TestLongFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements LongFunction<Boolean> {
        //@ also public normal_behavior
        //@   ensures \result == (value > 2 ? Boolean.TRUE : Boolean.FALSE);
        //@ pure
        @Override
        public Boolean apply(long value) {
            return value > 2 ? Boolean.TRUE : Boolean.FALSE;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        Boolean r = f.apply(3L);
        //@ check r == Boolean.TRUE;
    }

    public static void arbitrary(LongFunction<Boolean> f) {
        int[] a = { 5 };
        int k = 7;
        /*@ nullable */ Boolean r = f.apply(3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongFunction<Boolean> f) {
        /*@ nullable */ Boolean r = f.apply(3L);
        //@ check r != Boolean.TRUE;
    }

    public static void wrong_lambda() {
        LongFunction<Boolean> f = (value) -> value > 2 ? Boolean.TRUE : Boolean.FALSE;
        /*@ nullable */ Boolean r = f.apply(3L);
        //@ check r != Boolean.TRUE;
    }
}
