import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestStreamMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        limits(sample());
        skip(sample());
        badLimit(sample());
        badSkip(sample());
        distinct();
        sorted();
        peek();
        list();
        nullable(null);
        mapToDoubleNull(sample());
        flatMapNull(sample());
        flatMapToIntNull(sample());
        flatMapToLongNull(sample());
        flatMapToDoubleNull(sample());
        peekNull(sample());
        takeWhileNull(sample());
        dropWhileNull(sample());
        mapMultiNull(sample());
        mapMultiToIntNull(sample());
        mapMultiToLongNull(sample());
        mapMultiToDoubleNull(sample());
        reduceNull(sample());
        minNull(sample());
        maxNull(sample());
        reduce((y, z) -> y);
        build();
        addAfterBuild();
        infinite();
        iterateNull();
        close(sample());
        closeNull(sample());
        split(sample());
        System.out.println("DONE");
    }

    static Stream<String> sample() {
        return Stream.of("a", "b", "c");
    }

    public static void limits(Stream<String> s) {
        //-RAC@ assume s.values.length == 3;
        long n = s.limit(2).count();
        //@ check n == 2;
    }

    public static void skip(Stream<String> s) {
        //-RAC@ assume s.values.length == 3;
        long n = s.skip(1).count();
        //@ check n == 2;
    }

    public static void badLimit(Stream<String> s) {
        try {
            s.limit(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badSkip(Stream<String> s) {
        try {
            s.skip(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void distinct() {
        long n = Stream.of("a", "a").distinct().count();
        //@ check 0 < n && n <= 2;
    }

    public static void sorted() {
        long n = Stream.of("b", "a").sorted().count();
        //@ check n == 2;
    }

    public static void peek() {
        long n = Stream.of("b", "a").peek(y -> { }).count();
        //@ check n == 2;
    }

    public static void list() {
        List<String> l = Stream.of("b", "a").toList();
        int n = l.size();
        //@ check n == 2;
    }

    public static void nullable(/*@ nullable */ String x) {
        long n = Stream.ofNullable(x).count();
        //@ check n == (x == null ? 0 : 1);
    }

    public static void mapToDoubleNull(Stream<String> s) {
        try {
            s.mapToDouble(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapNull(Stream<String> s) {
        try {
            s.flatMap(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapToIntNull(Stream<String> s) {
        try {
            s.flatMapToInt(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapToLongNull(Stream<String> s) {
        try {
            s.flatMapToLong(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void flatMapToDoubleNull(Stream<String> s) {
        try {
            s.flatMapToDouble(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void peekNull(Stream<String> s) {
        try {
            s.peek(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void takeWhileNull(Stream<String> s) {
        try {
            s.takeWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void dropWhileNull(Stream<String> s) {
        try {
            s.dropWhile(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiNull(Stream<String> s) {
        try {
            s.mapMulti(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiToIntNull(Stream<String> s) {
        try {
            s.mapMultiToInt(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiToLongNull(Stream<String> s) {
        try {
            s.mapMultiToLong(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapMultiToDoubleNull(Stream<String> s) {
        try {
            s.mapMultiToDouble(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void reduceNull(Stream<String> s) {
        try {
            s.reduce(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void minNull(Stream<String> s) {
        try {
            s.min(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void maxNull(Stream<String> s) {
        try {
            s.max(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void reduce(BinaryOperator<String> f) {
        try {
            /*@ nullable */ String r = Stream.<String>empty().reduce("x", f);
            Optional<String> p = Stream.<String>empty().reduce(f);
            boolean b = p.isPresent();
            //@ check r == "x" && !b;
        } catch (RuntimeException e) {
        }
    }

    public static void build() {
        Stream.Builder<String> b = Stream.<String>builder();
        b.add("a");
        long n = b.build().count();
        //@ check n == 1;
    }

    public static void addAfterBuild() {
        Stream.Builder<String> b = Stream.<String>builder();
        b.build();
        try {
            b.add("a");
            //@ unreachable;
        } catch (IllegalStateException e) {
        }
    }

    public static void infinite() {
        long n = Stream.generate(() -> "a").limit(4).count();
        //@ check n <= 4;
        Object s = Stream.iterate("a", y -> y);
        Object r = Stream.iterate("a", y -> false, y -> y);
        //@ check s != r;
    }

    public static void iterateNull() {
        try {
            Stream.iterate("a", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void close(Stream<String> s) {
        Stream<String> r = s.onClose(() -> { });
        //-RAC@ check r.values == s.values;
    }

    public static void closeNull(Stream<String> s) {
        try {
            s.onClose(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void split(Stream<String> s) {
        Spliterator<String> r = s.spliterator();
        //@ check r != null;
    }
}
