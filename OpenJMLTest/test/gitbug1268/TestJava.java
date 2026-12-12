// Fields with type arguments in anonymous and local classes declared in a method (#1268)
import java.util.Iterator;
import java.util.List;
import java.util.function.Supplier;

public class TestJava {
    static class Box<T> {
        public /*@ nullable */ T v;
        //@ ensures \result == v;
        //@ pure
        public /*@ nullable */ T get() { return v; }
    }

    static class NBox<T> {
        public T v;
        NBox(T v) { this.v = v; }
        //@ ensures \result == v;
        //@ pure
        public T get() { return v; }
    }

    void anon() {
        Object o = new Object() {
            List<String> f;
            /*@ nullable */ NBox<List<String>> g;
            //@ requires g != null;
            void m() {
                List<String> s = g.get();
                //@ assert s != null; // OK: type arguments are non-null by default
            }
        };
    }

    void local() {
        class Loc {
            /*@ nullable */ NBox<String> f;
            //@ requires f != null;
            void m() {
                String s = f.get();
                //@ assert s != null; // OK
            }
        }
    }

    // The shape found in Apache Commons Lang (ClassUtils.hierarchy)
    static Iterable<String> iter() {
        return new Iterable<String>() {
            /*@ nullable */ List<String> list;
            @Override
            //@ skipesc
            public Iterator<String> iterator() {
                return List.of("a").iterator();
            }
        };
    }

    // An anonymous class in a lambda in a field initializer
    Supplier<Object> sup = () -> new Object() { /*@ nullable */ List<String> f; };
}
