import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestCollectorsMore {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        collect();
        fresh();
        functions(y -> y, y -> true);
        numbers();
        teeingNull();
        mapNull();
        System.out.println("DONE");
    }

    public static void collect() {
        List<String> a = Stream.of("a", "b").collect(Collectors.toUnmodifiableList());
        Set<String> b = Stream.of("a", "b").collect(Collectors.toUnmodifiableSet());
        String c = Stream.of("a", "b").collect(Collectors.joining(","));
        //@ check a != null && b != null && c != null;
    }

    public static void fresh() {
        Object a = Collectors.counting();
        Object b = Collectors.counting();
        Object c = Collectors.joining();
        Object d = Collectors.joining(",", "(", ")");
        //@ check a != b && b != c && c != d;
    }

    public static void functions(Function<String, String> f, Predicate<String> p) {
        Object[] a = { Collectors.mapping(f, Collectors.counting()), Collectors.filtering(p, Collectors.counting()), Collectors.collectingAndThen(Collectors.<String>counting(), y -> y),
            Collectors.groupingBy(f), Collectors.groupingBy(f, Collectors.counting()), Collectors.groupingByConcurrent(f), Collectors.partitioningBy(p), Collectors.toMap(f, f), Collectors.toConcurrentMap(f, f), Collectors.toUnmodifiableMap(f, f) };
        //@ check a[0] != a[1] && a[3] != a[4];
    }

    public static void numbers() {
        Object a = Collectors.<String>summingInt(y -> 1);
        Object b = Collectors.<String>averagingLong(y -> 1);
        Object c = Collectors.<String>summarizingDouble(y -> 1);
        Object d = Collectors.<Integer>reducing(0, (y, z) -> y);
        //@ check a != b && c != d;
    }

    public static void teeingNull() {
        try {
            Collectors.teeing(Collectors.<String>counting(), Collectors.<String>counting(), null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void mapNull() {
        try {
            Collectors.<String, String, String>toUnmodifiableMap(null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
