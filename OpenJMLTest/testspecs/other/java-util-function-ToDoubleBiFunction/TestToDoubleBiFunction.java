import java.util.function.*;

public class TestToDoubleBiFunction {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        wrong_lambda();
        System.out.println("DONE");
    }

    static class Impl implements ToDoubleBiFunction<Object, Object> {
        //@ also public normal_behavior
        //@   ensures \result == (t == u ? 3.0 : 4.0);
        //@ pure
        @Override
        public double applyAsDouble(Object t, Object u) {
            return t == u ? 3.0 : 4.0;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        double r = f.applyAsDouble(Boolean.TRUE, Boolean.TRUE);
        //@ check r == 3.0;
    }

    public static void arbitrary(ToDoubleBiFunction<Object, Object> f) {
        int[] a = { 5 };
        int k = 7;
        double r = f.applyAsDouble(Boolean.TRUE, Boolean.TRUE);
        //@ check a.length == 1 && k == 7;
    }

    public static void wrong_arbitrary(ToDoubleBiFunction<Object, Object> f) {
        double r = f.applyAsDouble(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3.0;
    }

    public static void wrong_lambda() {
        ToDoubleBiFunction<Object, Object> f = (t, u) -> t == u ? 3.0 : 4.0;
        double r = f.applyAsDouble(Boolean.TRUE, Boolean.TRUE);
        //@ check r != 3.0;
    }
}
