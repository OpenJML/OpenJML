// Lambdas and method references as arguments: the postconditions of the callee are about the argument itself, not a copy of it
import java.util.*;
import java.util.function.*;

public class Args {

    //@ public normal_behavior
    //@   ensures \result == e;
    //@ pure
    public static <E> E id(E e) {
        return e;
    }

    //@ public normal_behavior
    //@   ensures \result == s;
    //@ pure
    public static Supplier<Object> same(Supplier<Object> s) {
        return s;
    }

    //@ public normal_behavior
    //@   ensures \result == s;
    //@ pure
    public static Supplier<Object> other(Supplier<Object> s) {
        return new Supplier<Object>() { public Object get() { return s.get(); } }; // ERROR
    }

    //@ public normal_behavior
    //@   ensures \result.length == s.length && \result[0] == s[0];
    //@ pure
    @SafeVarargs
    public static <E> E[] varargs(E... s) {
        return s;
    }

    static class Holder {
        Holder(Supplier<Object> s) {
            this.s = s;
        }
        Supplier<Object> s;
    }

    static class Derived extends Holder {
        Derived() {
            super(() -> "derived"); // no statement may precede this call
        }
    }

    static String text() {
        return "method";
    }

    public static void main(String... args) {
        Supplier<Object> s = id(() -> "lambda");
        Supplier<Object> m = id(Args::text);
        System.out.println(s.get() + " " + m.get());
        s = same(() -> "lambda");
        m = same(Args::text);
        System.out.println(s.get() + " " + m.get());
        List<Runnable> l = List.of(() -> {});
        System.out.println(l.size());
        Supplier<Object>[] a = varargs(() -> "a", () -> "b");
        System.out.println(a[1].get());
        System.out.println(new Derived().s.get());
        s = other(() -> "other");
        System.out.println("DONE");
    }
}
