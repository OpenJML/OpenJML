import java.util.LongSummaryStatistics;

public class TestLongSummaryStatistics {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        wrong_empty_3();
        wrong_empty_4();
        wrong_empty_5();
        accumulate();
        wrong_accumulate_1();
        wrong_accumulate_2();
        wrong_accumulate_3();
        wrong_accumulate_4();
        withValues();
        wrong_withValues_1();
        wrong_withValues_2();
        wrong_withValues_3();
        wrong_withValues_4();
        combine();
        wrong_combine_1();
        wrong_combine_2();
        wrong_combine_3();
        wrong_combine_4();
        badArguments();
        System.out.println("DONE");
    }

    public static void empty() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getCount() == 0;
        //@ check s.getSum() == 0;
        //@ check s.getMin() == Long.MAX_VALUE;
        //@ check s.getMax() == Long.MIN_VALUE;
        //@ check s.getAverage() == 0.0;
    }

    public static void accumulate() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getCount() == 3;
        //@ check s.getSum() == 11;
        //@ check s.getMin() == -2;
        //@ check s.getMax() == 10;
    }

    public static void withValues() {
        LongSummaryStatistics s = new LongSummaryStatistics(4, 1, 9, 20);
        //@ check s.getCount() == 4;
        //@ check s.getSum() == 20;
        //@ check s.getMin() == 1 && s.getMax() == 9;
        LongSummaryStatistics z = new LongSummaryStatistics(0, 5, 1, 20);
        //@ check z.getCount() == 0 && z.getSum() == 0;
    }

    public static void combine() {
        LongSummaryStatistics a = new LongSummaryStatistics();
        a.accept(5);
        LongSummaryStatistics b = new LongSummaryStatistics();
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
            new LongSummaryStatistics(-1, 0, 0, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
        try {
            new LongSummaryStatistics(1, 5, 4, 0);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrong_empty_1() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getCount() != 0;
    }

    public static void wrong_empty_2() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getSum() != 0;
    }

    public static void wrong_empty_3() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getMin() != Long.MAX_VALUE;
    }

    public static void wrong_empty_4() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getMax() != Long.MIN_VALUE;
    }

    public static void wrong_empty_5() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        //@ check s.getAverage() != 0.0;
    }

    public static void wrong_accumulate_1() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getCount() != 3;
    }

    public static void wrong_accumulate_2() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getSum() != 11;
    }

    public static void wrong_accumulate_3() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getMin() != -2;
    }

    public static void wrong_accumulate_4() {
        LongSummaryStatistics s = new LongSummaryStatistics();
        s.accept(3);
        s.accept(-2);
        s.accept(10);
        //@ check s.getMax() != 10;
    }

    public static void wrong_withValues_1() {
        LongSummaryStatistics s = new LongSummaryStatistics(4, 1, 9, 20);
        //@ check s.getCount() != 4;
    }

    public static void wrong_withValues_2() {
        LongSummaryStatistics s = new LongSummaryStatistics(4, 1, 9, 20);
        //@ check s.getSum() != 20;
    }

    public static void wrong_withValues_3() {
        LongSummaryStatistics s = new LongSummaryStatistics(4, 1, 9, 20);
        //@ check !(s.getMin() == 1 && s.getMax() == 9);
    }

    public static void wrong_withValues_4() {
        LongSummaryStatistics z = new LongSummaryStatistics(0, 5, 1, 20);
        //@ check !(z.getCount() == 0 && z.getSum() == 0);
    }

    public static void wrong_combine_1() {
        LongSummaryStatistics a = new LongSummaryStatistics();
        a.accept(5);
        LongSummaryStatistics b = new LongSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check a.getCount() != 3;
    }

    public static void wrong_combine_2() {
        LongSummaryStatistics a = new LongSummaryStatistics();
        a.accept(5);
        LongSummaryStatistics b = new LongSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check a.getSum() != 8;
    }

    public static void wrong_combine_3() {
        LongSummaryStatistics a = new LongSummaryStatistics();
        a.accept(5);
        LongSummaryStatistics b = new LongSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check !(a.getMin() == 1 && a.getMax() == 5);
    }

    public static void wrong_combine_4() {
        LongSummaryStatistics a = new LongSummaryStatistics();
        a.accept(5);
        LongSummaryStatistics b = new LongSummaryStatistics();
        b.accept(1);
        b.accept(2);
        a.combine(b);
        //@ check b.getCount() != 2;
    }
}
