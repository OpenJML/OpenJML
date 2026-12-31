import java.lang.*;
import java.util.function.Supplier;

public class TestThreadLocal {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        set_get("v");
        initial();
        separate("v", "w");
        withInitial(() -> "s");
        withInitial_null();
        System.out.println("DONE");
    }

    public static void set_get(Object v) {
        ThreadLocal<Object> t = new ThreadLocal<>();
        t.set(v);
        /*@ nullable */ Object o = t.get();
        //@ check o == v;
        /*@ nullable */ Object p = t.get();
        //@ check p == v;
        t.set(null);
        /*@ nullable */ Object n = t.get();
        //@ check n == null;
    }

    public static void initial() {
        ThreadLocal<Object> t = new ThreadLocal<Object>();
        /*@ nullable */ Object o = t.get();
        //@ check o == null;
        t.set("x");
        t.remove();
        /*@ nullable */ Object p = t.get();
        //@ check p == null;
    }

    public static void separate(Object v, Object w) {
        ThreadLocal<Object> t = new ThreadLocal<>();
        ThreadLocal<Object> u = new ThreadLocal<>();
        t.set(v);
        u.set(w);
        /*@ nullable */ Object o = t.get();
        //@ check o == v;
    }

    public static void withInitial(Supplier<Object> s) {
        ThreadLocal<Object> t = ThreadLocal.withInitial(s);
        /*@ nullable */ Object o = t.get();
        /*@ nullable */ Object p = t.get();
        //@ check o == p;
    }

    public static void withInitial_null() {
        boolean thrown = false;
        try { ThreadLocal.withInitial(null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }
}
