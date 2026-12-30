import java.util.*;

// The type of a returned value is that of the call, not that of the declaration of its class with its type variables.
// Otherwise, for a final class, two calls with different type arguments are contradictory (#1494).
public class TestJava {

    static final class F<T> { }

    static class S<T, U> { }

    static final class D<T> extends S<String, T> implements Iterable<T> {
        @org.jmlspecs.annotation.SkipEsc
        public Iterator<T> iterator() { throw new RuntimeException(); }
    }

    static F<String> fs() { return new F<String>(); }

    static F<Integer> fi() { return new F<Integer>(); }

    static F<?> fw() { return new F<Integer>(); }

    static <X> F<X> fx() { return new F<X>(); }

    static D<String> ds() { return new D<String>(); }

    static D<Integer> di() { return new D<Integer>(); }

    static Optional<String> os() { return Optional.of("a"); }

    static Optional<Integer> oi() { return Optional.of(1); }

    public static void wrong_final() {
        Object x = fs();
        Object y = fi();
        //@ check false;
    }

    public static void wrong_wildcard() {
        Object x = fs();
        Object y = fw();
        Object z = fi();
        //@ check false;
    }

    public static void wrong_method() {
        F<String> x = TestJava.<String>fx();
        F<Integer> y = TestJava.<Integer>fx();
        //@ check false;
    }

    public static void wrong_supertypes() {
        Object x = ds();
        Object y = di();
        //@ check false;
    }

    public static void wrong_library() {
        Object x = os();
        Object y = oi();
        //@ check false;
    }

    public static void types() {
        Object x = fs();
        Object y = fi();
        //@ check \typeof(x) <:= \type(F<String>);
        //@ check \typeof(y) <:= \type(F<Integer>);
    }

    public static void supertypes(D<Integer> d) {
        Object x = di();
        //@ check \typeof(x) <:= \type(S<String,Integer>);
        //@ check \typeof(d) <:= \type(S<String,Integer>);
    }

    static class H<T> {
        //@ requires \type(T) != \type(Integer);
        //@ pure
        public H() { }

        //@ requires \type(T) != \type(Integer);
        //@ pure
        public void m() { }
    }

    // Also if the class is not final
    public static void wrong_new() {
        Object x = new S<String,String>();
        Object y = new S<String,Integer>();
        //@ check false;
    }

    // The type variables of a class have their actual values in the specs of its constructors and methods
    public static void typeArguments(H<String> h) {
        Object x = new H<Object>();
        h.m();
    }

    public static void wrong_typeArgumentNew() {
        Object x = new H<Integer>();
    }

    public static void wrong_typeArgument(H<Integer> h) {
        h.m();
    }
}
