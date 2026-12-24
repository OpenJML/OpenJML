// Local and anonymous classes inherit the enclosing class's nullable_by_default (#1326).
// Each assert p != null must be reported.
import java.util.function.Supplier;

//@ nullable_by_default
public class TestJava {
    class Inner { void m(String p) { //@ assert p != null;
    } }

    void inMethod() {
        class Loc { void m(String p) { //@ assert p != null;
        } }
        Object o = new Object() { void m(String p) { //@ assert p != null;
        } };
    }

    Object inField = new Object() { void m(String p) { //@ assert p != null;
    } };

    static { Object o = new Object() { void m(String p) { //@ assert p != null;
    } }; }

    Supplier<Object> inLambda = () -> new Object() { void m(String p) { //@ assert p != null;
    } };

    class Inner2 {
        void inInnerMethod() {
            class Loc2 { void m(String p) { //@ assert p != null;
            } }
        }
    }
}
