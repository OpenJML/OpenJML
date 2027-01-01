import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestLongStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make(new long[]{1, 2, 3});
        ofNull(null);
        limits();
        badLimit(LongStream.of(3, 1, 2), -1L);
        badSkip(LongStream.of(3, 1, 2), -1L);
        map(y -> y);
        filter(y -> y > 1);
        filterNull(LongStream.of(3, 1, 2));
        mapNull(LongStream.of(3, 1, 2));
        peekNull(LongStream.of(3, 1, 2));
        flatMapNull(LongStream.of(3, 1, 2));
        forEachNull(LongStream.of(3, 1, 2));
        takeWhileNull(LongStream.of(3, 1, 2));
        dropWhileNull(LongStream.of(3, 1, 2));
        mapMultiNull(LongStream.of(3, 1, 2));
        anyMatchNull(LongStream.of(3, 1, 2));
        mapToObjNull(LongStream.of(3, 1, 2));
        reduceNull(LongStream.of(3, 1, 2));
        collectNull(LongStream.of(3, 1, 2));
        emptyResults();
        extremes();
        match();
        reduce((y, z) -> y + z);
        array();
        concat();
        concatNull(LongStream.of(3, 1, 2));
        build();
        addAfterBuild();
        infinite();
        generateNull();
        iterateNull();
        range(3, 5);
        minimum();
        effects(LongStream.of(3, 1, 2));
        System.out.println("DONE");
    }

    public static void make(long[] a) {
        LongStream s = LongStream.of(a);
        LongStream e = LongStream.empty();
        LongStream o = LongStream.of((long)7);
        //-RAC@ check s.values.length == a.length && e.values.length == 0 && o.values.length == 1;
        long n = s.count();
        long m = e.count();
        //@ check n == a.length && m == 0;
    }

    public static void ofNull(long /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            LongStream.of(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void limits() {
        long n = LongStream.of(3, 1, 2).limit(2).count();
        long m = LongStream.of(3, 1, 2).skip(1).count();
        long k = LongStream.of(3, 1, 2).skip(9).count();
        //@ check n == 2 && m == 2 && k == 0;
    }

    public static void badLimit(LongStream s, long n) {
        //@ assume n < 0;
        try {
            s.limit(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(LongStream s, long n) {
        //@ assume n < 0;
        try {
            s.skip(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void map(LongUnaryOperator f) {
        long n = LongStream.of(3, 1, 2).map(f).count();
        long m = LongStream.of(3, 1, 2).boxed().count();
        long k = LongStream.of(3, 1, 2).sorted().count();
        long p = LongStream.of(3, 1, 2).peek(y -> { }).count();
        //@ check n == 3 && m == 3 && k == 3 && p == 3;
    }

    public static void filter(LongPredicate f) {
        long n = LongStream.of(3, 1, 2).filter(f).count();
        long m = LongStream.of(3, 1, 2).takeWhile(f).count();
        long k = LongStream.of(3, 1, 2).dropWhile(f).count();
        long p = LongStream.of(3, 1, 2).distinct().count();
        //@ check n <= 3 && m <= 3 && k <= 3 && 0 < p && p <= 3;
    }

    public static void filterNull(LongStream s) {
        try {
            s.filter(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapNull(LongStream s) {
        try {
            s.map(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void peekNull(LongStream s) {
        try {
            s.peek(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapNull(LongStream s) {
        try {
            s.flatMap(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void forEachNull(LongStream s) {
        try {
            s.forEach(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void takeWhileNull(LongStream s) {
        try {
            s.takeWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void dropWhileNull(LongStream s) {
        try {
            s.dropWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiNull(LongStream s) {
        try {
            s.mapMulti(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void anyMatchNull(LongStream s) {
        try {
            s.anyMatch(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapToObjNull(LongStream s) {
        try {
            s.mapToObj(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void reduceNull(LongStream s) {
        try {
            s.reduce(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void collectNull(LongStream s) {
        try {
            s.collect(null, null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void emptyResults() {
        long n = LongStream.empty().sum();
        OptionalLong a = LongStream.empty().min();
        OptionalLong b = LongStream.empty().findFirst();
        OptionalDouble c = LongStream.empty().average();
        boolean p = a.isPresent() || b.isPresent() || c.isPresent();
        //@ check n == 0 && !p;
    }

    public static void extremes() {
        OptionalLong a = LongStream.of(3, 1).max();
        OptionalLong b = LongStream.of(3, 1).findAny();
        boolean p = a.isPresent() && b.isPresent();
        //@ check p;
    }

    public static void match() {
        try {
            boolean a = LongStream.empty().anyMatch(y -> true);
            boolean b = LongStream.empty().allMatch(y -> false);
            boolean c = LongStream.empty().noneMatch(y -> true);
            //@ check !a && b && c;
        } catch (RuntimeException e) {
        }
    }

    public static void reduce(LongBinaryOperator f) {
        try {
            long n = LongStream.empty().reduce(5, f);
            boolean b = LongStream.empty().reduce(f).isPresent();
            //@ check n == 5 && !b;
        } catch (RuntimeException e) {
        }
    }

    public static void array() {
        long[] a = LongStream.of(3, 1, 2).toArray();
        long n = LongStream.of(3, 1, 2).summaryStatistics().getCount();
        //@ check a.length == 3 && n == 3;
    }

    public static void concat() {
        long n = LongStream.concat(LongStream.of(3, 1), LongStream.of((long)2)).count();
        //@ check n == 3;
    }

    public static void concatNull(LongStream s) {
        try {
            LongStream.concat(s, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void build() {
        LongStream.Builder b = LongStream.builder();
        b.add((long)1).add((long)2);
        long n = b.build().count();
        //@ check n == 2;
    }

    public static void addAfterBuild() {
        LongStream.Builder b = LongStream.builder();
        b.build();
        try {
            b.add((long)1);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void infinite() {
        long n = LongStream.generate(() -> 1).limit(4).count();
        //@ check n <= 4;
        Object s = LongStream.iterate(1, y -> y);
        Object r = LongStream.iterate(1, y -> y < 5, y -> y + 1);
        //@ check s != r;
    }

    public static void generateNull() {
        try {
            LongStream.generate(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void iterateNull() {
        try {
            LongStream.iterate(1, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void range(int i, int j) {
        //@ assume i <= j;
        long n = LongStream.range(i, j).count();
        long m = LongStream.rangeClosed(i, j).count();
        long k = LongStream.range(j, i).count();
        //@ check n == j - i && m == n + 1 && k == 0;
    }

    public static void minimum() {
        OptionalLong a = LongStream.of(3, 1, 2).min();
        //-RAC@ check a._value <= 1;
    }

    public static void effects(LongStream s) {
        try {
            s.forEach(y -> { });
        } catch (RuntimeException e) {
        }
    }
}
