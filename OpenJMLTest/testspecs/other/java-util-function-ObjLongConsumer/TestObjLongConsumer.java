import java.util.function.*;

public class TestObjLongConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        System.out.println("DONE");
    }

    static class Impl implements ObjLongConsumer<Object> {
        public long last = 0L;

        //@ also public normal_behavior
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(Object t, long value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(Boolean.TRUE, 3L);
        //@ check f.last == 3L;
    }

    public static void arbitrary(ObjLongConsumer<Object> f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(Boolean.TRUE, 3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ObjLongConsumer<Object> f, Impl g) {
        //@ assume g.last == 0L;
        f.accept(Boolean.TRUE, 3L);
        //@ check g.last != 0L;
    }
}
