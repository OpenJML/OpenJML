import java.util.function.*;

public class TestDoubleSupplier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements DoubleSupplier {
        //@ also public normal_behavior
        //@   ensures \result == (4.0);
        //@ pure
        @Override
        public double getAsDouble() {
            return 4.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.getAsDouble();
        //@ check r == 4.0;
    }

    public static void arbitrary(DoubleSupplier f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.getAsDouble();
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoubleSupplier f) {
        double r = f.getAsDouble();
        //@ check r != 4.0;
    }

    public static void wrong_lambda() {
        DoubleSupplier f = () -> 4.0;
        double r = f.getAsDouble();
        //@ check r != 4.0;
    }
}
