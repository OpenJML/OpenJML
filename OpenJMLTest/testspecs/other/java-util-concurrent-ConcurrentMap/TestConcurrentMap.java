import java.util.concurrent.*;

public class TestConcurrentMap {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        putIfAbsent(new ConcurrentHashMap<String,Integer>(), "a", 1);
        System.out.println("DONE");
    }

    public static void putIfAbsent(ConcurrentMap<String,Integer> m, String k, Integer v) {
        //@ assume m.isEmpty();
        /*@ nullable */ Integer x = m.putIfAbsent(k, v);
        /*@ nullable */ Integer y = m.get(k);
        //@ check x == null && y == v;
    }
}
