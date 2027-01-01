import java.util.function.*;

public class TestBooleanSupplier {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        implementation();
        arbitrary(new Impl());
        wrong_arbitrary(new Impl());
        System.out.println("DONE");
    }

    static class Impl implements BooleanSupplier {
        //-RAC@ public represents value = true;

        //@ also public normal_behavior
        //@   ensures \result;
        //@ pure
        @Override
        public boolean getAsBoolean() {
            return true;
        }
    }

    public static void implementation() {
        Impl f = new Impl();
        boolean r = f.getAsBoolean();
        //@ check r;
    }

    public static void arbitrary(BooleanSupplier f) {
        int[] a = { 5 };
        boolean r = f.getAsBoolean();
        //@ check a.length == 1;
    }

    public static void wrong_arbitrary(BooleanSupplier f) {
        boolean r = f.getAsBoolean();
        //@ check !r;
    }
}
