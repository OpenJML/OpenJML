import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestIntStreamMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make(new int[]{1, 2, 3});
        ofNull(null);
        limits();
        badLimit(IntStream.of(3, 1, 2), -1L);
        badSkip(IntStream.of(3, 1, 2), -1L);
        map(y -> y);
        filter(y -> y > 1);
        filterNull(IntStream.of(3, 1, 2));
        mapNull(IntStream.of(3, 1, 2));
        peekNull(IntStream.of(3, 1, 2));
        flatMapNull(IntStream.of(3, 1, 2));
        forEachNull(IntStream.of(3, 1, 2));
        takeWhileNull(IntStream.of(3, 1, 2));
        dropWhileNull(IntStream.of(3, 1, 2));
        mapMultiNull(IntStream.of(3, 1, 2));
        anyMatchNull(IntStream.of(3, 1, 2));
        mapToObjNull(IntStream.of(3, 1, 2));
        reduceNull(IntStream.of(3, 1, 2));
        collectNull(IntStream.of(3, 1, 2));
        emptyResults();
        extremes();
        match();
        reduce((y, z) -> y + z);
        array();
        concat();
        concatNull(IntStream.of(3, 1, 2));
        build();
        addAfterBuild();
        infinite();
        generateNull();
        iterateNull();
        range(3, 5);
        minimum();
        effects(IntStream.of(3, 1, 2));
        System.out.println("DONE");
    }

    public static void make(int[] a) {
        IntStream s = IntStream.of(a);
        IntStream e = IntStream.empty();
        IntStream o = IntStream.of((int)7);
        //-RAC@ check s.values.length == a.length && e.values.length == 0 && o.values.length == 1;
        long n = s.count();
        long m = e.count();
        //@ check n == a.length && m == 0;
    }

    public static void ofNull(int /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            IntStream.of(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void limits() {
        long n = IntStream.of(3, 1, 2).limit(2).count();
        long m = IntStream.of(3, 1, 2).skip(1).count();
        long k = IntStream.of(3, 1, 2).skip(9).count();
        //@ check n == 2 && m == 2 && k == 0;
    }

    public static void badLimit(IntStream s, long n) {
        //@ assume n < 0;
        try {
            s.limit(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(IntStream s, long n) {
        //@ assume n < 0;
        try {
            s.skip(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void map(IntUnaryOperator f) {
        long n = IntStream.of(3, 1, 2).map(f).count();
        long m = IntStream.of(3, 1, 2).boxed().count();
        long k = IntStream.of(3, 1, 2).sorted().count();
        long p = IntStream.of(3, 1, 2).peek(y -> { }).count();
        //@ check n == 3 && m == 3 && k == 3 && p == 3;
    }

    public static void filter(IntPredicate f) {
        long n = IntStream.of(3, 1, 2).filter(f).count();
        long m = IntStream.of(3, 1, 2).takeWhile(f).count();
        long k = IntStream.of(3, 1, 2).dropWhile(f).count();
        long p = IntStream.of(3, 1, 2).distinct().count();
        //@ check n <= 3 && m <= 3 && k <= 3 && 0 < p && p <= 3;
    }

    public static void filterNull(IntStream s) {
        try {
            s.filter(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapNull(IntStream s) {
        try {
            s.map(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void peekNull(IntStream s) {
        try {
            s.peek(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapNull(IntStream s) {
        try {
            s.flatMap(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void forEachNull(IntStream s) {
        try {
            s.forEach(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void takeWhileNull(IntStream s) {
        try {
            s.takeWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void dropWhileNull(IntStream s) {
        try {
            s.dropWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiNull(IntStream s) {
        try {
            s.mapMulti(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void anyMatchNull(IntStream s) {
        try {
            s.anyMatch(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapToObjNull(IntStream s) {
        try {
            s.mapToObj(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void reduceNull(IntStream s) {
        try {
            s.reduce(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void collectNull(IntStream s) {
        try {
            s.collect(null, null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void emptyResults() {
        int n = IntStream.empty().sum();
        OptionalInt a = IntStream.empty().min();
        OptionalInt b = IntStream.empty().findFirst();
        OptionalDouble c = IntStream.empty().average();
        boolean p = a.isPresent() || b.isPresent() || c.isPresent();
        //@ check n == 0 && !p;
    }

    public static void extremes() {
        OptionalInt a = IntStream.of(3, 1).max();
        OptionalInt b = IntStream.of(3, 1).findAny();
        boolean p = a.isPresent() && b.isPresent();
        //@ check p;
    }

    public static void match() {
        try {
            boolean a = IntStream.empty().anyMatch(y -> true);
            boolean b = IntStream.empty().allMatch(y -> false);
            boolean c = IntStream.empty().noneMatch(y -> true);
            //@ check !a && b && c;
        } catch (RuntimeException e) {
        }
    }

    public static void reduce(IntBinaryOperator f) {
        try {
            int n = IntStream.empty().reduce(5, f);
            boolean b = IntStream.empty().reduce(f).isPresent();
            //@ check n == 5 && !b;
        } catch (RuntimeException e) {
        }
    }

    public static void array() {
        int[] a = IntStream.of(3, 1, 2).toArray();
        long n = IntStream.of(3, 1, 2).summaryStatistics().getCount();
        //@ check a.length == 3 && n == 3;
    }

    public static void concat() {
        long n = IntStream.concat(IntStream.of(3, 1), IntStream.of((int)2)).count();
        //@ check n == 3;
    }

    public static void concatNull(IntStream s) {
        try {
            IntStream.concat(s, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void build() {
        IntStream.Builder b = IntStream.builder();
        b.add((int)1).add((int)2);
        long n = b.build().count();
        //@ check n == 2;
    }

    public static void addAfterBuild() {
        IntStream.Builder b = IntStream.builder();
        b.build();
        try {
            b.add((int)1);
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void infinite() {
        long n = IntStream.generate(() -> 1).limit(4).count();
        //@ check n <= 4;
        Object s = IntStream.iterate(1, y -> y);
        Object r = IntStream.iterate(1, y -> y < 5, y -> y + 1);
        //@ check s != r;
    }

    public static void generateNull() {
        try {
            IntStream.generate(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void iterateNull() {
        try {
            IntStream.iterate(1, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void range(int i, int j) {
        //@ assume i <= j;
        long n = IntStream.range(i, j).count();
        long m = IntStream.rangeClosed(i, j).count();
        long k = IntStream.range(j, i).count();
        //@ check n == j - i && m == n + 1 && k == 0;
    }

    public static void minimum() {
        OptionalInt a = IntStream.of(3, 1, 2).min();
        //-RAC@ check a._value <= 1;
    }

    public static void effects(IntStream s) {
        try {
            s.forEach(y -> { });
        } catch (RuntimeException e) {
        }
    }
}
