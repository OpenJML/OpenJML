import java.util.IntSummaryStatistics;

public class TestIntSummaryStatistics {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        accumulate();
        withValues();
        combine();
        badArguments();
        System.out.println("DONE");
    }

    public static void empty() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        //@ assert s.getCount() == 0;
        //@ assert s.getSum() == 0;
        //@ assert s.getMin() == Integer.MAX_VALUE;
        //@ assert s.getMax() == Integer.MIN_VALUE;
        //@ assert s.getAverage() == 0.0;
    }

    public static void accumulate() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ assert s.getCount() == 3;
        //@ assert s.getSum() == 11;
        //@ assert s.getMin() == -2;
        //@ assert s.getMax() == 10;
    }

    public static void withValues() {
        IntSummaryStatistics s = new IntSummaryStatistics(4, 1, 9, 20);
        //@ assert s.getCount() == 4;
        //@ assert s.getSum() == 20;
        //@ assert s.getMin() == 1 && s.getMax() == 9;
        IntSummaryStatistics z = new IntSummaryStatistics(0, 5, 1, 20);
        //@ assert z.getCount() == 0 && z.getSum() == 0;
    }

    public static void combine() {
        IntSummaryStatistics a = new IntSummaryStatistics();
        a.accept(5);
        IntSummaryStatistics b = new IntSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ assert a.getCount() == 3;
        //@ assert a.getSum() == 8;
        //@ assert a.getMin() == 1 && a.getMax() == 5;
        //@ assert b.getCount() == 2;
    }

    public static void badArguments() {
        try {
            new IntSummaryStatistics(-1, 0, 0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new IntSummaryStatistics(1, 5, 4, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
