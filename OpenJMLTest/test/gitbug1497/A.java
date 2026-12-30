import java.util.List;
import java.util.Map;

// -Xlint:rawtypes reported the nested generic type arguments of parameters as raw types
public class A {
    static void m(List<List<String>> p) { }
    static void w(List<Class<?>> p, Map<String, List<Class<String>>> q) { }
    static void raw(List<List> p) { } // WARNS
}
