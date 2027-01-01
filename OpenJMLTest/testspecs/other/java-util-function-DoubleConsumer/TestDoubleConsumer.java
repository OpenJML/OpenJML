import java.util.function.*;

public class TestDoubleConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        andThen();
        andThen_null();
        System.out.println("DONE");
    }

    static class Impl implements DoubleConsumer {
        public double last = 0.0;

        //@ also public normal_behavior
        //@   requires !Double.isNaN(value);
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(double value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(3.0);
        //@ check f.last == 3.0;
    }

    public static void arbitrary(DoubleConsumer f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(3.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(DoubleConsumer f, Impl g) {
        //@ assume g.last == 0.0;
        f.accept(3.0);
        //@ check g.last != 0.0;
    }

    public static void andThen() {
        DoubleConsumer f = new Impl();
        DoubleConsumer g = f.andThen(f);
        //@ check g != null;
    }

    public static void andThen_null() {
        boolean thrown = false;
        try {
            new Impl().andThen(null);
        } catch (NullPointerException e) {
            thrown = true;
        }
        //@ check thrown;
    }
}
