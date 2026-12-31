import java.util.*;

public class TestDoubleSummaryStatistics {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        accumulate();
        one(2.5);
        averageOfNone();
        average();
        allNaN();
        acceptNaN();
        withValues();
        noValues();
        combine();
        badCount();
        badBounds();
        someNaN();
        combineNull(null);
        System.out.println("DONE");
    }

    public static void empty() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics();
        //@ check s.getCount() == 0 && s.getSum() == 0.0;
        //@ check s.getMin() == Double.POSITIVE_INFINITY && s.getMax() == Double.NEGATIVE_INFINITY;
    }

    public static void accumulate() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics();
        s.accept(3.0);
        s.accept(-2.0);
        //@ check s.getCount() == 2 && s.getMin() == -2.0 && s.getMax() == 3.0;
    }

    public static void one(double x) {
        //@ assume !Double.isNaN(x);
        DoubleSummaryStatistics s = new DoubleSummaryStatistics();
        s.accept(x);
        //@ check s.getMin() == x && s.getMax() == x && s.getSum() == x;
    }

    public static void averageOfNone() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics();
        double a = s.getAverage();
        //@ check a == 0.0;
    }

    public static void average() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics(4, 1.0, 9.0, 20.0);
        double a = s.getAverage();
        //@ check a == 5.0;
    }

    public static void allNaN() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics(2, Double.NaN, Double.NaN, Double.NaN);
        boolean b = Double.isNaN(s.getMax());
        //@ check b;
    }

    public static void acceptNaN() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics();
        s.accept(Double.NaN);
        boolean b = Double.isNaN(s.getMin());
        //@ check b;
    }

    public static void withValues() {
        DoubleSummaryStatistics s = new DoubleSummaryStatistics(4, 1.0, 9.0, 20.0);
        //@ check s.getCount() == 4 && s.getSum() == 20.0;
        //@ check s.getMin() == 1.0 && s.getMax() == 9.0;
    }

    public static void noValues() {
        DoubleSummaryStatistics z = new DoubleSummaryStatistics(0, 5.0, 1.0, 20.0);
        //@ check z.getCount() == 0 && z.getSum() == 0.0;
    }

    public static void combine() {
        DoubleSummaryStatistics a = new DoubleSummaryStatistics();
        a.accept(5.0);
        DoubleSummaryStatistics b = new DoubleSummaryStatistics();
        b.accept(1.0);
        a.combine(b);
        //@ check a.getCount() == 2 && a.getMin() == 1.0 && a.getMax() == 5.0 && b.getCount() == 1;
    }

    public static void badCount() {
        try {
            new DoubleSummaryStatistics(-1, 0, 0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badBounds() {
        try {
            new DoubleSummaryStatistics(1, 5.0, 4.0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void someNaN() {
        try {
            new DoubleSummaryStatistics(1, Double.NaN, 4.0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void combineNull(/*@ nullable */ DoubleSummaryStatistics b) {
        //@ assume b == null;
        try {
            new DoubleSummaryStatistics().combine(b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
