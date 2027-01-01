import java.util.stream.*;
import java.util.*;
import java.util.function.*;

public class TestCollectorOf {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        of(() -> new ArrayList<String>(), (l, x) -> l.add(x), (l, m) -> { l.addAll(m); return l; });
        ofNull(null, () -> new ArrayList<String>(), (l, x) -> l.add(x), (l, m) -> { l.addAll(m); return l; });
        ofNullFinisher(null, () -> new ArrayList<String>(), (l, x) -> l.add(x), (l, m) -> { l.addAll(m); return l; });
        System.out.println("DONE");
    }

    public static void of(Supplier<List<String>> s, BiConsumer<List<String>, String> a, BinaryOperator<List<String>> b) {
        Collector<String, List<String>, List<String>> c = Collector.of(s, a, b);
        Collector<String, List<String>, Integer> d = Collector.of(s, a, b, l -> l.size(), Collector.Characteristics.UNORDERED);
        Object x = c;
        Object y = d;
        //@ check x != y;
    }

    public static void ofNull(/*@ nullable */ Supplier<List<String>> z, Supplier<List<String>> s, BiConsumer<List<String>, String> a, BinaryOperator<List<String>> b) {
        //@ assume z == null;
        try {
            Collector.of(z, a, b);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofNullFinisher(/*@ nullable */ Function<List<String>, String> f, Supplier<List<String>> s, BiConsumer<List<String>, String> a, BinaryOperator<List<String>> b) {
        //@ assume f == null;
        try {
            Collector.of(s, a, b, f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
