import java.util.concurrent.atomic.*;

public class TestLongAdder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        add(3L, -5L);
        increment();
        decrement();
        reset();
        sumThenReset();
        separate(new LongAdder(), new LongAdder());
        conversions();
        System.out.println("DONE");
    }

    public static void construct() {
        LongAdder a = new LongAdder();
        long r = a.sum();
        //@ check r == 0;
    }

    public static void add(long x, long y) {
        //@ assume -1000 <= x <= 1000 && -1000 <= y <= 1000;
        LongAdder a = new LongAdder();
        a.add(x);
        a.add(y);
        long r = a.sum();
        //@ check r == x + y;
    }

    public static void increment() {
        LongAdder a = new LongAdder();
        a.increment();
        a.increment();
        //@ check a.sum() == 2;
    }

    public static void decrement() {
        LongAdder a = new LongAdder();
        a.decrement();
        //@ check a.sum() == -1;
    }

    public static void reset() {
        LongAdder a = new LongAdder();
        a.add(5);
        a.reset();
        //@ check a.sum() == 0;
    }

    public static void sumThenReset() {
        LongAdder a = new LongAdder();
        a.add(5);
        long r = a.sumThenReset();
        //@ check r == 5 && a.sum() == 0;
    }

    public static void separate(LongAdder a, LongAdder b) {
        //@ assume a != b && a.sum() == 0;
        long old = b.sum();
        a.add(5);
        //@ check a.sum() == 5 && b.sum() == old;
    }

    public static void conversions() {
        LongAdder a = new LongAdder();
        a.add(5);
        long r = a.longValue();
        //@ check r == 5;
        int i = a.intValue();
        float f = a.floatValue();
        double d = a.doubleValue();
        String s = a.toString();
        //@ check s != null && a.sum() == 5;
    }
}
