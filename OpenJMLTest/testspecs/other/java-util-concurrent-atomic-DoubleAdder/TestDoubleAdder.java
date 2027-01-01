import java.util.concurrent.atomic.*;

public class TestDoubleAdder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        add();
        wrong_add();
        reset();
        sumThenReset();
        conversions();
        System.out.println("DONE");
    }

    public static void construct() {
        DoubleAdder a = new DoubleAdder();
        double r = a.sum();
        //@ check r == 0.0;
    }

    public static void add() {
        DoubleAdder a = new DoubleAdder();
        DoubleAdder b = new DoubleAdder();
        a.add(2.0);
        //@ check b.sum() == 0.0;
    }

    public static void wrong_add() {
        DoubleAdder a = new DoubleAdder();
        a.add(2.0);
        //@ check a.sum() != 2.0;
    }

    public static void reset() {
        DoubleAdder a = new DoubleAdder();
        a.add(5.0);
        a.reset();
        //@ check a.sum() == 0.0;
    }

    public static void sumThenReset() {
        DoubleAdder a = new DoubleAdder();
        double r = a.sumThenReset();
        //@ check r == 0.0 && a.sum() == 0.0;
        a.add(5.0);
        a.sumThenReset();
        //@ check a.sum() == 0.0;
    }

    public static void conversions() {
        DoubleAdder a = new DoubleAdder();
        double d = a.doubleValue();
        //@ check d == 0.0;
        int i = a.intValue();
        float f = a.floatValue();
        long n = a.longValue();
        String s = a.toString();
        //@ check s != null && a.sum() == 0.0;
    }
}
