import java.util.function.*;

public class TestSupplier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        System.out.println("DONE");
    }

    static class Impl implements Supplier<Object> {
        //-RAC@ public represents valuex = Boolean.TRUE;

        //@ also public normal_behavior
        //@   ensures \result == Boolean.TRUE;
        //@ pure
        @Override
        public Object get() {
            return Boolean.TRUE;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        Object r = f.get();
        //@ check r == Boolean.TRUE;
    }

    public static void arbitrary(Supplier<Object> f) {
        int[] a = { 5 };
        /*@ nullable */ Object r = f.get();
        //@ check a.length == 1;
    }

    public static void wrong_arbitrary(Supplier<Object> f) {
        /*@ nullable */ Object r = f.get();
        //@ check r != Boolean.TRUE;
    }
}
