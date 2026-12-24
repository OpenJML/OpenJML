// Run with --nullable-by-default: local and anonymous classes inherit the enclosing
// class's non_null_by_default (#1326). Each assignment of null to p must be reported.
import java.util.function.Supplier;

//@ non_null_by_default
public class TestJava {
    class Inner { void m(String p) { p = null;
    } }

    void inMethod() {
        class Loc { void m(String p) { p = null;
        } }
        Object o = new Object() { void m(String p) { p = null;
        } };
    }

    Object inField = new Object() { void m(String p) { p = null;
    } };

    static { Object o = new Object() { void m(String p) { p = null;
    } }; }

    Supplier<Object> inLambda = () -> new Object() { void m(String p) { p = null;
    } };
}
