import java.util.stream.*;
import java.util.*;

public class TestCollectorParts {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parts(Collectors.<String>counting());
        System.out.println("DONE");
    }

    public static void parts(Collector<String, ?, Long> c) {
        boolean b = c.supplier() != null && c.accumulator() != null && c.combiner() != null && c.finisher() != null;
        Set<Collector.Characteristics> s = c.characteristics();
        //@ check b && s != null;
    }
}
