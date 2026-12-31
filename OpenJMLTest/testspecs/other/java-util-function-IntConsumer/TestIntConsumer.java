import java.util.function.*;

public class TestIntConsumer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl(), new Impl());
        andThen();
        andThen_null();
        System.out.println("DONE");
    }

    static class Impl implements IntConsumer {
        public int last = 0;

        //@ also public normal_behavior
        //@   assignable last;
        //@   ensures last == value;
        @Override
        public void accept(int value) {
            last = value;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        f.accept(3);
        //@ check f.last == 3;
    }

    public static void arbitrary(IntConsumer f) {
        int[] a = { 5 };
        int k = 7;
        f.accept(3);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(IntConsumer f, Impl g) {
        //@ assume g.last == 0;
        f.accept(3);
        //@ check g.last != 0;
    }

    public static void andThen() {
        IntConsumer f = new Impl();
        IntConsumer g = f.andThen(f);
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
