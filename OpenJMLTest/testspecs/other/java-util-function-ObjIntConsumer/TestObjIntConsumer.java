import java.util.function.*;

public class TestObjIntConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        System.out.println("DONE");
    }

    static class Impl implements ObjIntConsumer<Object> {
        public int last = 0;

        //@ also public normal_behavior
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(Object t, int value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(Boolean.TRUE, 3);
        //@ check f.last == 3;
    }

    public static void arbitrary(ObjIntConsumer<Object> f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(Boolean.TRUE, 3);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ObjIntConsumer<Object> f, Impl g) {
        //@ assume g.last == 0;
        f.accept(Boolean.TRUE, 3);
        //@ check g.last != 0;
    }
}
