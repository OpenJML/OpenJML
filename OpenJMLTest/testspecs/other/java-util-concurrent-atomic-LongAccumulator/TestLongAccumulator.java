import java.util.concurrent.atomic.*;

public class TestLongAccumulator {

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
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        long r = a.get();
        //@ check r == 4L;
    }

    public static void wrong_accumulate() {
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        a.accumulate(9L);
        //@ check a.get() != 9L;
    }

    public static void accumulate() {
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        LongAccumulator b = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        a.accumulate(9L);
        //@ check b.get() == 4L;
    }

    public static void reset() {
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        a.accumulate(9L);
        a.reset();
        //@ check a.get() == 4L;
    }

    public static void getThenReset() {
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        long r = a.getThenReset();
        //@ check r == 4L && a.get() == 4L;
        a.accumulate(9L);
        a.getThenReset();
        //@ check a.get() == 4L;
    }

    public static void conversions() {
        LongAccumulator a = new LongAccumulator((x, y) -> x > y ? x : y, 4L);
        long r = a.longValue();
        //@ check r == 4L;
        int i = a.intValue();
        float f = a.floatValue();
        double d = a.doubleValue();
        String s = a.toString();
        //@ check s != null && a.get() == 4L;
    }
}
