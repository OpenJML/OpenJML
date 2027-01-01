import java.util.function.*;

public class TestLongSupplier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements LongSupplier {
        //@ also public normal_behavior
        //@   ensures \result == (4L);
        //@ pure
        @Override
        public long getAsLong() {
            return 4L;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        long r = f.getAsLong();
        //@ check r == 4L;
    }

    public static void arbitrary(LongSupplier f) {
        int[] a = { 5 };
        int k = 7;
        long r = f.getAsLong();
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongSupplier f) {
        long r = f.getAsLong();
        //@ check r != 4L;
    }

    public static void wrong_lambda() {
        LongSupplier f = () -> 4L;
        long r = f.getAsLong();
        //@ check r != 4L;
    }
}
