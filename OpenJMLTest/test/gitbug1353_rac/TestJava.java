import java.util.*;

// RAC of library methods whose preconditions are model methods with no executable code, or whose exceptional cases are
// hidden from RAC: no report for a call that is allowed (#1353)
public class TestJava {

    static void run(String name, Runnable r) {
        System.out.print(name + ": ");
        try {
            r.run();
            System.out.println("no exception");
        } catch (RuntimeException e) {
            System.out.println(e.getClass().getSimpleName());
        }
    }

    // The precondition of a method being compiled uses a library model method
    //@ requires Byte.parseable(s);
    //@ ensures \result == Byte.parseByte(s);
    static byte parse(String s) {
        return Byte.parseByte(s);
    }

    // The clause before the one that cannot be evaluated is still checked
    //@ requires i > 0;
    //@ requires Byte.parseable(s);
    static void positive(int i, String s) {
    }

    //@ requires i > 0;
    static void simple(int i) {
    }

    public static void main(String... args) {
        run("Byte.parseByte", () -> { Byte.parseByte("12"); });
        run("Byte.parseByte bad", () -> { Byte.parseByte("x"); });
        run("Byte.decode", () -> { Byte.decode("0x12"); });
        run("Short.parseShort", () -> { Short.parseShort("12"); });
        run("Short.decode bad", () -> { Short.decode("x"); });
        run("Integer.parseInt bad", () -> { Integer.parseInt("x"); });
        run("Long.parseLong bad", () -> { Long.parseLong("x"); });
        run("Double.parseDouble bad", () -> { Double.parseDouble("x"); });
        run("String.charAt", () -> { "abc".charAt(5); });
        run("BitSet.get", () -> { new BitSet(8).get(-1); });
        run("TreeMap.get", () -> { ((Map) new TreeMap<String,String>(Map.of("a", "b"))).get(5); });
        run("TreeSet.contains", () -> { new TreeSet<Object>(Set.of("a")).contains(5); });
        run("Queue.element", () -> { new ArrayDeque<String>().element(); });
        run("Optional.get", () -> { Optional.empty().get(); });
        run("Optional.orElseThrow", () -> { Optional.empty().orElseThrow(); });
        run("parse", () -> { parse("12"); });
        run("positive", () -> { positive(1, "12"); });
        run("wrong positive", () -> { positive(-1, "12"); });
        run("wrong simple", () -> { simple(-1); });
        System.out.println("END");
    }
}
