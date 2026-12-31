// Methods of an anonymous class created in a lambda are verified (#1337): each assert must be reported
import java.util.function.Supplier;

public class L {
    Supplier<Object> f = () -> new Object() { void m(String p) { //@ assert false;
    } };
    void k() { Supplier<Object> g = () -> new Object() { void m(String p) { //@ assert false;
    } }; }
}
