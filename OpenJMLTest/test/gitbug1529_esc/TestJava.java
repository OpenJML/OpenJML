// A method whose body contains a class with a method that inherits the same specification cases (#1529)
public class TestJava {

    interface I {
        //@ requires i > 0; ensures \result > 0;
        //@ also
        //@ requires i < 0; ensures \result < 0;
        //@ pure
        int f(int i);
    }

    static class Good implements I {
        public int f(int i) {
            I n = new I() { public int f(int j) { return j > 0 ? 1 : -1; } };
            return n.f(i);
        }
    }

    // The outer method's own preconditions select the case to check, not those of the inner method
    static class Wrong implements I {
        public int f(int i) {
            I n = new I() { public int f(int j) { return j > 0 ? 1 : -1; } };
            n.f(1);
            return 5; // wrong if i < 0
        }
    }

    static class WrongInner implements I {
        public int f(int i) {
            I n = new I() { public int f(int j) { return 5; } }; // wrong if j < 0
            return i > 0 ? 1 : -1;
        }
    }
}
