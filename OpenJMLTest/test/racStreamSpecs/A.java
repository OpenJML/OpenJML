// The Stream and BaseStream specs that use model fields are not for RAC: they gave warnings, and filter's aborted compilation
import java.util.*;
import java.util.stream.*;
public class A {
  public static void main(String... a) {
    System.out.println(Stream.of("a","bb","c").filter(s -> s.length() == 1).map(s -> s + "x").count());
    System.out.println(Stream.of("q").toArray().length + " " + Stream.of("a","b").toArray(String[]::new).length);
    System.out.println(Stream.empty().count() + " " + Stream.of("a","b").findFirst().get() + " " + Stream.of("z").findAny().get());
    System.out.println(Stream.of("a","b").anyMatch(s -> s.equals("b")) + " " + Stream.of("a").allMatch(s -> s.equals("b")) + " " + Stream.of("a").noneMatch(s -> s.equals("b")));
    Stream.of("a","b").forEach(s -> System.out.println(s));
    Stream.of("c","d").forEachOrdered(s -> System.out.println(s));
    try { Stream.of("c").forEachOrdered(s -> { throw new IllegalStateException(); }); } catch (IllegalStateException e) { System.out.println("threw"); }
    System.out.println(Stream.of("a","b").collect(Collectors.toList()));
    System.out.println(Stream.of("a").iterator().next() + " " + Stream.of("a").isParallel() + " " + Stream.of("a","b").parallel().isParallel());
    System.out.println(Stream.of("a").mapToInt(s -> s.length()).sum());
    Stream.of("a").close();
    System.out.println("END");
  }
}
