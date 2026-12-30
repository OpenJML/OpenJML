// #1379: RAC crashed on a for-each loop over an Iterable whose type arguments are not those of Iterable: a raw type,
// a class with no type arguments, a class with more than one
import org.jmlspecs.annotation.*;
import java.util.*;

public class Test {
    static class Strings implements Iterable<String> {
        public Iterator<String> iterator() { return List.of("s", "t").iterator(); }
    }

    static class NullableStrings implements Iterable<@Nullable String> {
        public Iterator<@Nullable String> iterator() { return Arrays.<@Nullable String>asList("u", null).iterator(); }
    }

    static class Second<K, V> implements Iterable<V> {
        List<V> values = new ArrayList<>();
        public Iterator<V> iterator() { return values.iterator(); }
    }

    @SuppressWarnings("rawtypes")
    static void raw(List c) {
        for (Object o : c) { System.out.println(o); }
    }

    public static void main(String... args) {
        System.out.println("raw");
        raw(List.of("a", 1));
        System.out.println("no type arguments");
        for (String s : new Strings()) { System.out.println(s.length()); }
        System.out.println("no type arguments, nullable elements");
        for (String s : new NullableStrings()) { System.out.println(s); } // null
        System.out.println("two type arguments");
        Second<@Nullable String, Integer> two = new Second<>();
        two.values.add(7);
        for (Integer i : two) { System.out.println(i + 1); }
        for (int i : two) { System.out.println(i + 2); }
        System.out.println("END");
    }
}
