import java.util.function.*;

public class TestLongConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        andThen();
        andThen_null();
        System.out.println("DONE");
    }

    static class Impl implements LongConsumer {
        public long last = 0L;

        //@ also public normal_behavior
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(long value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(3L);
        //@ check f.last == 3L;
    }

    public static void arbitrary(LongConsumer f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(3L);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(LongConsumer f, Impl g) {
        //@ assume g.last == 0L;
        f.accept(3L);
        //@ check g.last != 0L;
    }

    public static void andThen() {
        LongConsumer f = new Impl();
        LongConsumer g = f.andThen(f);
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
