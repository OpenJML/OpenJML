import java.util.function.*;

public class TestIntSupplier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements IntSupplier {
        //@ also public normal_behavior
        //@   ensures \result == (4);
        //@ pure
        @Override
        public int getAsInt() {
            return 4;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        int r = f.getAsInt();
        //@ check r == 4;
    }

    public static void arbitrary(IntSupplier f) {
        int[] a = { 5 };
        int k = 7;
        int r = f.getAsInt();
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntSupplier f) {
        int r = f.getAsInt();
        //@ check r != 4;
    }

    public static void wrong_lambda() {
        IntSupplier f = () -> 4;
        int r = f.getAsInt();
        //@ check r != 4;
    }
}
