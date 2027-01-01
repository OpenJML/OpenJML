import java.util.function.IntSupplier;

// A method whose body contains a class with a method that inherits the same specification case (#1529)
public class TestJava {

    interface I {
        //@ requires i > 0; ensures \result > 0;
        //@ also
        //@ requires i < 0; ensures \result < 0;
        int f(int i);
    }

    static class Good implements I {
        public int f(int i) {
            I n = new I() { public int f(int j) { return j > 0 ? 1 : -1; } };
            return n.f(i);
        }
    }

    // The outer method's own precondition selects the case to check, not that of the inner method
    static class Wrong implements I {
        public int f(int i) {
            I n = new I() { public int f(int j) { return j > 0 ? 1 : -1; } };
            n.f(1);
            return 5; // wrong if i < 0
        }
    }

    interface Old {
        //@ old int k = i; requires i > 0; ensures \result > k && \result > \old(i);
        int f(int i);
    }

    static class OuterOld implements Old {
        public int f(int i) {
            class Local implements Old { public int f(int i) { return i + 1; } }
            return new Local().f(i);
        }
    }

    // The inner class overrides the method that contains it
    static class B {
        //@ ensures \result == 1;
        int g() {
            return new B() { int g() { return 1; } }.g();
        }
    }

    // The case is that of a library method
    IntSupplier library() {
        return new IntSupplier() {
            public int getAsInt() {
                return new IntSupplier() { public int getAsInt() { return 6; } }.getAsInt();
            }
        };
    }

    public static void main(String... args) {
        System.out.println(new Good().f(3) + " " + new Good().f(-3));
        System.out.println(new OuterOld().f(3));
        System.out.println(new B().g());
        System.out.println(new TestJava().library().getAsInt());
        System.out.println(new Wrong().f(3));
        System.out.println("no violation so far");
        System.out.println(new Wrong().f(-3));
        System.out.println("END");
    }
}
