import java.lang.*;

public class TestInheritableThreadLocal {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        set_get("v");
        System.out.println("DONE");
    }

    public static void set_get(Object v) {
        InheritableThreadLocal<Object> t = new InheritableThreadLocal<>();
        t.set(v);
        /*@ nullable */ Object o = t.get();
        //@ check o == v;
        t.set(null);
        /*@ nullable */ Object n = t.get();
        //@ check n == null;
    }
}
