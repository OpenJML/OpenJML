import java.util.function.*;

public class TestObjDoubleConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        System.out.println("DONE");
    }

    static class Impl implements ObjDoubleConsumer<Object> {
        public double last = 0.0;

        //@ also public normal_behavior
        //@   requires !Double.isNaN(value);
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(Object t, double value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(Boolean.TRUE, 3.0);
        //@ check f.last == 3.0;
    }

    public static void arbitrary(ObjDoubleConsumer<Object> f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(Boolean.TRUE, 3.0);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ObjDoubleConsumer<Object> f, Impl g) {
        //@ assume g.last == 0.0;
        f.accept(Boolean.TRUE, 3.0);
        //@ check g.last != 0.0;
    }
}
