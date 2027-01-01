import java.util.concurrent.atomic.*;

public class TestDoubleAccumulator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_accumulate();
        accumulate();
        reset();
        getThenReset();
        conversions();
        System.out.println("DONE");
    }

    public static void construct() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        double r = a.get();
        //@ check r == 4.0;
    }

    public static void wrong_accumulate() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        a.accumulate(9.0);
        //@ check a.get() != 9.0;
    }

    public static void accumulate() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        DoubleAccumulator b = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        a.accumulate(9.0);
        //@ check b.get() == 4.0;
    }

    public static void reset() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        a.accumulate(9.0);
        a.reset();
        //@ check a.get() == 4.0;
    }

    public static void getThenReset() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        double r = a.getThenReset();
        //@ check r == 4.0 && a.get() == 4.0;
        a.accumulate(9.0);
        a.getThenReset();
        //@ check a.get() == 4.0;
    }

    public static void conversions() {
        DoubleAccumulator a = new DoubleAccumulator((x, y) -> x > y ? x : y, 4.0);
        double r = a.doubleValue();
        //@ check r == 4.0;
        int i = a.intValue();
        float f = a.floatValue();
        long d = a.longValue();
        String s = a.toString();
        //@ check s != null && a.get() == 4.0;
    }
}
