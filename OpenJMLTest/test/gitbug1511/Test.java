import java.util.function.*;

// The failing checks need a counterexample, which has the values of the lambda expressions, named by their text (#1511)
public class Test {

    // The text is shortened between the parentheses
    public static void parameters() {
        BiFunction<Object, Object, Object> f = (t, u) -> u;
        //@ assert f == null; // ERROR
    }

    // The text has a parenthesis or a quote in a literal
    public static void parenthesis() {
        Supplier<Object> f = () -> "(";
        //@ assert f == null; // ERROR
    }

    public static void quote() {
        Supplier<Object> g = () -> '"';
        //@ assert g == null; // ERROR
    }

    // Different lambda expressions are different objects
    public static void different() {
        BiFunction<Object, Object, Object> f = (t, u) -> u;
        BiFunction<Object, Object, Object> g = (t, u) -> t;
        //@ assert f != g;
    }
}
