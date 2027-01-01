import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestDoubleStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make(new double[]{1, 2, 3});
        ofNull(null);
        limits();
        badLimit(DoubleStream.of(3, 1, 2), -1L);
        badSkip(DoubleStream.of(3, 1, 2), -1L);
        map(y -> y);
        filter(y -> y > 1);
        filterNull(DoubleStream.of(3, 1, 2));
        mapNull(DoubleStream.of(3, 1, 2));
        peekNull(DoubleStream.of(3, 1, 2));
        flatMapNull(DoubleStream.of(3, 1, 2));
        forEachNull(DoubleStream.of(3, 1, 2));
        takeWhileNull(DoubleStream.of(3, 1, 2));
        dropWhileNull(DoubleStream.of(3, 1, 2));
        mapMultiNull(DoubleStream.of(3, 1, 2));
        anyMatchNull(DoubleStream.of(3, 1, 2));
        mapToObjNull(DoubleStream.of(3, 1, 2));
        reduceNull(DoubleStream.of(3, 1, 2));
        collectNull(DoubleStream.of(3, 1, 2));
        emptyResults();
        extremes();
        match();
        reduce((y, z) -> y + z);
        array();
        concat();
        concatNull(DoubleStream.of(3, 1, 2));
        build();
        addAfterBuild();
        infinite();
        generateNull();
        iterateNull();
        effects(DoubleStream.of(3, 1, 2));
        System.out.println("DONE");
    }

    public static void make(double[] a) {
        DoubleStream s = DoubleStream.of(a);
        DoubleStream e = DoubleStream.empty();
        DoubleStream o = DoubleStream.of((double)7);
        //-RAC@ check s.values.length == a.length && e.values.length == 0 && o.values.length == 1;
        long n = s.count();
        long m = e.count();
        //@ check n == a.length && m == 0;
    }

    public static void ofNull(double /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            DoubleStream.of(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void limits() {
        long n = DoubleStream.of(3, 1, 2).limit(2).count();
        long m = DoubleStream.of(3, 1, 2).skip(1).count();
        long k = DoubleStream.of(3, 1, 2).skip(9).count();
        //@ check n == 2 && m == 2 && k == 0;
    }

    public static void badLimit(DoubleStream s, long n) {
        //@ assume n < 0;
        try {
            s.limit(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(DoubleStream s, long n) {
        //@ assume n < 0;
        try {
            s.skip(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void map(DoubleUnaryOperator f) {
        long n = DoubleStream.of(3, 1, 2).map(f).count();
        long m = DoubleStream.of(3, 1, 2).boxed().count();
        long k = DoubleStream.of(3, 1, 2).sorted().count();
        long p = DoubleStream.of(3, 1, 2).peek(y -> { }).count();
        //@ check n == 3 && m == 3 && k == 3 && p == 3;
    }

    public static void filter(DoublePredicate f) {
        long n = DoubleStream.of(3, 1, 2).filter(f).count();
        long m = DoubleStream.of(3, 1, 2).takeWhile(f).count();
        long k = DoubleStream.of(3, 1, 2).dropWhile(f).count();
        long p = DoubleStream.of(3, 1, 2).distinct().count();
        //@ check n <= 3 && m <= 3 && k <= 3 && 0 < p && p <= 3;
    }

    public static void filterNull(DoubleStream s) {
        try {
            s.filter(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapNull(DoubleStream s) {
        try {
            s.map(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void peekNull(DoubleStream s) {
        try {
            s.peek(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapNull(DoubleStream s) {
        try {
            s.flatMap(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void forEachNull(DoubleStream s) {
        try {
            s.forEach(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void takeWhileNull(DoubleStream s) {
        try {
            s.takeWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void dropWhileNull(DoubleStream s) {
        try {
            s.dropWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiNull(DoubleStream s) {
        try {
            s.mapMulti(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void anyMatchNull(DoubleStream s) {
        try {
            s.anyMatch(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapToObjNull(DoubleStream s) {
        try {
            s.mapToObj(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void reduceNull(DoubleStream s) {
        try {
            s.reduce(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void collectNull(DoubleStream s) {
        try {
            s.collect(null, null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void emptyResults() {
        double n = DoubleStream.empty().sum();
        OptionalDouble a = DoubleStream.empty().min();
        OptionalDouble b = DoubleStream.empty().findFirst();
        OptionalDouble c = DoubleStream.empty().average();
        boolean p = a.isPresent() || b.isPresent() || c.isPresent();
        //@ check n == 0 && !p;
    }

    public static void extremes() {
        OptionalDouble a = DoubleStream.of(3, 1).max();
        OptionalDouble b = DoubleStream.of(3, 1).findAny();
        boolean p = a.isPresent() && b.isPresent();
        //@ check p;
    }

    public static void match() {
        try {
            boolean a = DoubleStream.empty().anyMatch(y -> true);
            boolean b = DoubleStream.empty().allMatch(y -> false);
            boolean c = DoubleStream.empty().noneMatch(y -> true);
            //@ check !a && b && c;
        } catch (RuntimeException e) {
        }
    }

    public static void reduce(DoubleBinaryOperator f) {
        try {
            double n = DoubleStream.empty().reduce(5, f);
            boolean b = DoubleStream.empty().reduce(f).isPresent();
            //@ check n == 5 && !b;
        } catch (RuntimeException e) {
        }
    }

    public static void array() {
        double[] a = DoubleStream.of(3, 1, 2).toArray();
        long n = DoubleStream.of(3, 1, 2).summaryStatistics().getCount();
        //@ check a.length == 3 && n == 3;
    }

    public static void concat() {
        long n = DoubleStream.concat(DoubleStream.of(3, 1), DoubleStream.of((double)2)).count();
        //@ check n == 3;
    }

    public static void concatNull(DoubleStream s) {
        try {
            DoubleStream.concat(s, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void build() {
        DoubleStream.Builder b = DoubleStream.builder();
        b.add((double)1).add((double)2);
        long n = b.build().count();
        //@ check n == 2;
    }

    public static void addAfterBuild() {
        DoubleStream.Builder b = DoubleStream.builder();
        b.build();
        try {
            b.add((double)1);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void infinite() {
        long n = DoubleStream.generate(() -> 1).limit(4).count();
        //@ check n <= 4;
        Object s = DoubleStream.iterate(1, y -> y);
        Object r = DoubleStream.iterate(1, y -> y < 5, y -> y + 1);
        //@ check s != r;
    }

    public static void generateNull() {
        try {
            DoubleStream.generate(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void iterateNull() {
        try {
            DoubleStream.iterate(1, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void effects(DoubleStream s) {
        try {
            s.forEach(y -> { });
        } catch (RuntimeException e) {
        }
    }
}
