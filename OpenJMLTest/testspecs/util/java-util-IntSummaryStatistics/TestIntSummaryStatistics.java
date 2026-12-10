import java.util.IntSummaryStatistics;

public class TestIntSummaryStatistics {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty();
        accumulate();
        wrong_accumulate();
        withValues();
        wrong_withValues();
        combine();
        wrong_combine();
        badArguments();
        System.out.println("DONE");
    }

    public static void empty() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        //@ check s.getCount() == 0;
        //@ check s.getSum() == 0;
        //@ check s.getMin() == Integer.MAX_VALUE;
        //@ check s.getMax() == Integer.MIN_VALUE;
        //@ check s.getAverage() == 0.0;
    }

    public static void accumulate() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getCount() == 3;
        //@ check s.getSum() == 11;
        //@ check s.getMin() == -2;
        //@ check s.getMax() == 10;
    }

    public static void withValues() {
        IntSummaryStatistics s = new IntSummaryStatistics(4, 1, 9, 20);
        //@ check s.getCount() == 4;
        //@ check s.getSum() == 20;
        //@ check s.getMin() == 1 && s.getMax() == 9;
        IntSummaryStatistics z = new IntSummaryStatistics(0, 5, 1, 20);
        //@ check z.getCount() == 0 && z.getSum() == 0;
    }

    public static void combine() {
        IntSummaryStatistics a = new IntSummaryStatistics();
        a.accept(5);
        IntSummaryStatistics b = new IntSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check a.getCount() == 3;
        //@ check a.getSum() == 8;
        //@ check a.getMin() == 1 && a.getMax() == 5;
        //@ check b.getCount() == 2;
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

    public static void wrong_empty() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        //@ check s.getCount() != 0;
        //@ check s.getSum() != 0;
        //@ check s.getMin() != Integer.MAX_VALUE;
        //@ check s.getMax() != Integer.MIN_VALUE;
        //@ check s.getAverage() != 0.0;
    }

    public static void wrong_accumulate() {
        IntSummaryStatistics s = new IntSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getCount() != 3;
        //@ check s.getSum() != 11;
        //@ check s.getMin() != -2;
        //@ check s.getMax() != 10;
    }

    public static void wrong_withValues() {
        IntSummaryStatistics s = new IntSummaryStatistics(4, 1, 9, 20);
        //@ check s.getCount() != 4;
        //@ check s.getSum() != 20;
        //@ check !(s.getMin() == 1 && s.getMax() == 9);
        IntSummaryStatistics z = new IntSummaryStatistics(0, 5, 1, 20);
        //@ check !(z.getCount() == 0 && z.getSum() == 0);
    }

    public static void wrong_combine() {
        IntSummaryStatistics a = new IntSummaryStatistics();
        a.accept(5);
        IntSummaryStatistics b = new IntSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check a.getCount() != 3;
        //@ check a.getSum() != 8;
        //@ check !(a.getMin() == 1 && a.getMax() == 5);
        //@ check b.getCount() != 2;
    }
}
