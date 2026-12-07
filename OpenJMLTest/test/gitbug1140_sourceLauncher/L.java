import java.util.*;
import java.util.function.*;

public class L {
    static <T> T id(T t) { return t; }

    public static void main(String[] args) {
        List<String> l = new ArrayList<>();
        l.add(id("x"));
        Supplier<List<String>> s = () -> l;
        System.out.println("hello " + s.get());
    }
}
