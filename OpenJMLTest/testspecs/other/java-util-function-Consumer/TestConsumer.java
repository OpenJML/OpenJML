import java.util.function.*;

public class TestConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        andThen();
        andThen_null();
        System.out.println("DONE");
    }

    static class Impl implements Consumer<Object> {
        public /*@ nullable */ Object last = null;

        //@ also public normal_behavior
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(Object value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(Boolean.TRUE);
        //@ check f.last == Boolean.TRUE;
    }

    public static void arbitrary(Consumer<Object> f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(Consumer<Object> f, Impl g) {
        //@ assume g.last == null;
        f.accept(Boolean.TRUE);
        //@ check g.last != null;
    }

    public static void andThen() {
        Consumer<Object> f = new Impl();
        Consumer<Object> g = f.andThen(f);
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
